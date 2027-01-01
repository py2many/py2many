import ast
import re
import textwrap
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

from py2many.analysis import get_id, is_global, is_void_function
from py2many.clike import class_for_typename
from py2many.declaration_extractor import DeclarationExtractor
from py2many.exceptions import AstClassUsedBeforeDeclaration, AstNotImplementedError
from py2many.inference import InferTypesTransformer, get_inferred_type
from py2many.rewriters import camel_case
from py2many.tracer import defined_before, is_list

from .clike import (
    BLOOD_COPY_TYPES,
    BLOOD_INT_TYPES,
    BLOOD_NUMERIC_TYPES,
    CLikeTranspiler,
    blood_cast,
)
from .inference import get_inferred_blood_type, map_type
from .plugins import (
    ATTR_DISPATCH_TABLE,
    CLASS_DISPATCH_TABLE,
    DISPATCH_MAP,
    FUNC_DISPATCH_TABLE,
    FUNC_USINGS_MAP,
    SMALL_DISPATCH_MAP,
    SMALL_USINGS_MAP,
    _escape_blood_interp_str,
)

# Python str methods -> Blood std.text equivalents.
_STR_METHODS = {
    "lower": "std.text.lower",
    "upper": "std.text.upper",
    "strip": "std.text.trim",
    "lstrip": "std.text.trim_start",
    "rstrip": "std.text.trim_end",
    "split": None,
    "replace": None,
    "find": None,
    "startswith": None,
    "endswith": None,
    "capitalize": None,
    "join": None,
}

# Python str.is*() predicates -> Blood std.text byte/char checks.
_STR_PREDICATES = {
    "isdigit": "std.text.is_ascii_digit",
    "isalpha": "std.text.is_ascii_alpha",
    "isspace": "std.text.is_ascii_space",
    "isupper": "std.text.is_ascii_upper",
    "islower": "std.text.is_ascii_lower",
    "isalnum": None,
}

_BLOOD_IGNORED_MODULES = {
    "argparse_dataclass",
    "dataclasses",
    "typing",
    "ctypes",
    "enum",
    "adt",
    "math",
    "os",
    "sys",
    "tempfile",
    "py2many.spec",
    "py2many.smt",
    "py2many.theorem",
}


class BloodNoneCompareRewriter(ast.NodeTransformer):
    def visit_Compare(self, node):
        right = self.visit(node.comparators[0])
        if isinstance(right, ast.Constant) and right.value is None:
            node.left = ast.Call(
                func=ast.Name(id="Option.Some", ctx=ast.Load()),
                args=[node.left],
                lineno=node.left.lineno,
                keywords=[],
            )
        return node


class BloodStringJoinRewriter(ast.NodeTransformer):
    def visit_Call(self, node):
        self.generic_visit(node)
        if isinstance(node.func, ast.Attribute) and node.func.attr == "join":
            if (
                len(node.args) == 1
                and isinstance(node.func.value, ast.Constant)
                and isinstance(node.func.value.value, str)
            ):
                node._blood_str_join = True
        return node


def _indent_block(text: str, spaces: int = 4) -> str:
    prefix = " " * spaces
    lines = text.splitlines()
    return "\n".join(f"{prefix}{line}" if line.strip() else "" for line in lines)


def _mutates_self(node) -> bool:
    for n in ast.walk(node):
        if isinstance(n, (ast.Assign, ast.AugAssign)):
            target = n.targets[0] if isinstance(n, ast.Assign) else n.target
            if (
                isinstance(target, ast.Attribute)
                and isinstance(target.value, ast.Name)
                and target.value.id == "self"
            ):
                return True
    return False


def _returns_self(node) -> bool:
    for n in ast.walk(node):
        if (
            isinstance(n, ast.Return)
            and isinstance(n.value, ast.Name)
            and n.value.id == "self"
        ):
            return True
    return False


def _param_mutated_in_place(fn_node: ast.FunctionDef) -> Set[str]:
    """Return parameter names mutated in-place (subscripts or mutating methods)."""
    params = {a.arg for a in fn_node.args.args if a.arg != "self"}
    mutated: Set[str] = set()
    for n in ast.walk(fn_node):
        if isinstance(n, (ast.Assign, ast.AugAssign)):
            targets = n.targets if isinstance(n, ast.Assign) else [n.target]
            for t in targets:
                root = t
                while isinstance(root, (ast.Subscript, ast.Attribute)):
                    root = root.value
                if isinstance(root, ast.Name) and root.id in params and root is not t:
                    mutated.add(root.id)
        elif isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute):
            if n.func.attr in (
                "append",
                "extend",
                "push",
                "pop",
                "insert",
                "remove",
                "clear",
                "sort",
            ):
                root = n.func.value
                while isinstance(root, (ast.Subscript, ast.Attribute)):
                    root = root.value
                if isinstance(root, ast.Name) and root.id in params:
                    mutated.add(root.id)
    return mutated


def _param_reassigned(fn_node: ast.FunctionDef) -> Set[str]:
    """Return parameter names directly reassigned inside the function body."""
    params = {a.arg for a in fn_node.args.args if a.arg != "self"}
    reassigned: Set[str] = set()
    stack = list(fn_node.body)
    while stack:
        s = stack.pop()
        if isinstance(
            s, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)
        ):
            continue
        if isinstance(s, (ast.Assign, ast.AugAssign)):
            targets = s.targets if isinstance(s, ast.Assign) else [s.target]
            for t in targets:
                if isinstance(t, ast.Name) and t.id in params:
                    reassigned.add(t.id)
        stack.extend(ast.iter_child_nodes(s))
    return reassigned


class BloodTranspiler(CLikeTranspiler):
    NAME = "blood"

    def __init__(self, no_prologue: bool = False):
        super().__init__()
        CLikeTranspiler._default_type = "_"
        self._no_prologue = no_prologue
        self._statement_separator = ""
        self._dispatch_map = DISPATCH_MAP
        self._small_dispatch_map = SMALL_DISPATCH_MAP
        self._small_usings_map = SMALL_USINGS_MAP
        self._func_dispatch_table = FUNC_DISPATCH_TABLE
        self._func_usings_map = FUNC_USINGS_MAP
        self._attr_dispatch_table = ATTR_DISPATCH_TABLE
        self._uses_print = False
        self._uses_argv = False
        self._uses_exit = False
        self._in_main = False
        self._main_returns_u8 = False
        self._helpers: Set[str] = set()
        self._fn_needs: Dict[str, Set[str]] = {}
        self._fn_mut_params: Dict[str, List[bool]] = {}
        self._class_invariants: Dict[str, Tuple[List[str], List[str]]] = {}
        self._dependent_types: Dict[str, str] = {}
        self._global_fn_vars: Set[str] = set()
        self._global_arrays: Set[str] = set()
        self._match_binding_names: List[Set[str]] = []
        self._sealed_classes: Set[str] = set()
        self._copy_structs: Set[str] = set()
        self._in_contract_expr = False
        self._contract_var_map: Dict[str, str] = {}
        self._current_class: Optional[str] = None
        self._current_fn_name: Optional[str] = None
        self._fn_return_types: Dict[str, str] = {}

    def _analyze_module(self, node: ast.Module):
        """Compute transitive Blood `needs` effects and in-place mutated params."""
        fn_nodes: Dict[str, ast.FunctionDef] = {}
        direct_needs: Dict[str, Set[str]] = {}
        calls: Dict[str, Set[str]] = {}

        def _collect_fn(fn: ast.FunctionDef, qualname: str):
            fn_nodes[qualname] = fn
            needs: Set[str] = set()
            callees: Set[str] = set()
            mut_set = _param_mutated_in_place(fn)
            self._fn_mut_params[qualname] = [
                a.arg in mut_set for a in fn.args.args if a.arg != "self"
            ]
            for sub in ast.walk(fn):
                if isinstance(sub, ast.Call):
                    fid = get_id(sub.func)
                    if fid == "print":
                        needs.add("std.sys.Stdio")
                    elif fid in ("open", "NamedTemporaryFile", "os.unlink"):
                        needs.add("std.sys.Fs")
                    elif fid == "sys.exit":
                        if not getattr(fn, "python_main", False):
                            needs.add("std.os.Libc")
                    elif fid:
                        callees.add(fid)
                    if isinstance(sub.func, ast.Attribute):
                        callees.add(sub.func.attr)
                elif (
                    isinstance(sub, ast.Attribute)
                    and sub.attr == "argv"
                    and get_id(sub.value) == "sys"
                ):
                    needs.add("std.sys.Env")
            direct_needs[qualname] = needs
            calls[qualname] = callees

        for stmt in node.body:
            if isinstance(stmt, ast.FunctionDef):
                _collect_fn(stmt, stmt.name)
            elif isinstance(stmt, ast.ClassDef):
                if "sealed" in [get_id(d) for d in stmt.decorator_list]:
                    self._sealed_classes.add(stmt.name)
                for member in stmt.body:
                    if isinstance(member, ast.FunctionDef):
                        _collect_fn(member, f"{stmt.name}.{member.name}")

        # Propagate needs and mutated-param requirements to fixed point
        self._fn_needs = {k: set(v) for k, v in direct_needs.items()}
        changed = True
        while changed:
            changed = False
            for fname, callees in calls.items():
                for callee in callees:
                    # Match exact name or method suffix
                    for target_name, target_needs in list(self._fn_needs.items()):
                        if target_name == callee or target_name.endswith(f".{callee}"):
                            before = len(self._fn_needs[fname])
                            self._fn_needs[fname] |= target_needs
                            if len(self._fn_needs[fname]) > before:
                                changed = True

    def visit_Module(self, node) -> str:
        self._reset()
        filename = getattr(node, "__file__", None)
        if filename is not None:
            self._module = Path(filename).stem

        self._analyze_module(node)

        docstring = getattr(node, "docstring_comment", None)
        items = [self.comment(docstring.value)] if docstring is not None else []

        body_items = {}
        for b in node.body:
            if not isinstance(b, ast.FunctionDef):
                body_items[b] = self.visit(b)
        for b in node.body:
            if isinstance(b, ast.FunctionDef):
                body_items[b] = self.visit(b)

        for b in node.body:
            rendered = body_items[b]
            if rendered and rendered.strip():
                items.append(rendered)

        return "\n\n".join(items)

    def usings(self) -> str:
        parts = ["namespace main"]

        if self._uses_print:
            parts.append(
                textwrap.dedent(
                    """\
                    priv fn py_print(s: str) needs { std.sys.Stdio } {
                        try { std.sys.Stdio.write_out("$s\\n")? } catch { _ => () }
                    }"""
                )
            )

        if self._uses_argv:
            parts.append(
                textwrap.dedent(
                    """\
                    priv fn py_argv() -> Vec<str> needs { std.sys.Env } {
                        let out: Vec<str> = []
                        let a0 = match std.os.argv0_bytes() {
                            .Some(b) => try { b.to_str()? } catch { _ => "" },
                            .None => "",
                        }
                        out.push(a0)
                        for a in std.os.args() {
                            out.push(a.clone())
                        }
                        return out
                    }"""
                )
            )

        if "py_fmt_vec" in self._helpers:
            parts.append(
                textwrap.dedent(
                    """\
                    priv fn py_fmt_vec<T: std.Show>(xs: Vec<T>) -> str {
                        let out = "["
                        let first = true
                        for x in xs {
                            if !first {
                                out.push(", ")
                            }
                            out.push("$x")
                            first = false
                        }
                        out.push("]")
                        return out
                    }"""
                )
            )

        if "py_fmt_vec_str" in self._helpers:
            parts.append(
                textwrap.dedent(
                    """\
                    priv fn py_fmt_vec_str(xs: Vec<str>) -> str {
                        let out = "["
                        let first = true
                        for x in xs {
                            if !first {
                                out.push(", ")
                            }
                            out.push("'$x'")
                            first = false
                        }
                        out.push("]")
                        return out
                    }"""
                )
            )

        if "py_sum_i32" in self._helpers:
            parts.append(
                textwrap.dedent(
                    """\
                    priv fn py_sum_i32(xs: Vec<i32>) -> i32 {
                        let acc: i32 = 0
                        for x in xs {
                            acc = acc + x
                        }
                        return acc
                    }"""
                )
            )

        if "py_vec_min" in self._helpers:
            parts.append(
                textwrap.dedent(
                    """\
                    priv fn py_vec_min<T: std.Ord + std.Copy>(xs: Vec<T>) -> T requires !xs.is_empty() {
                        let best = xs[0]
                        for i in 1u64..xs.len() {
                            if xs[i] < best {
                                best = xs[i]
                            }
                        }
                        return best
                    }"""
                )
            )

        if "py_vec_max" in self._helpers:
            parts.append(
                textwrap.dedent(
                    """\
                    priv fn py_vec_max<T: std.Ord + std.Copy>(xs: Vec<T>) -> T requires !xs.is_empty() {
                        let best = xs[0]
                        for i in 1u64..xs.len() {
                            if xs[i] > best {
                                best = xs[i]
                            }
                        }
                        return best
                    }"""
                )
            )

        if "py_reversed" in self._helpers:
            parts.append(
                textwrap.dedent(
                    """\
                    priv fn py_reversed<T: std.Clone>(xs: Vec<T>) -> Vec<T> {
                        let out: Vec<T> = []
                        let i = xs.len()
                        while i > 0u64 {
                            i = i - 1u64
                            out.push(xs[i].clone())
                        }
                        return out
                    }"""
                )
            )

        if "py_str_capitalize" in self._helpers:
            parts.append(
                textwrap.dedent(
                    """\
                    priv fn py_str_capitalize(s: str) -> str {
                        if s.is_empty() {
                            return ""
                        }
                        let lower = std.text.lower(s)
                        let first = std.text.upper(lower[0u64..1u64])
                        let rest = lower[1u64..lower.len()]
                        return std.text.concat(first, rest)
                    }"""
                )
            )

        if "py_str_all_bytes" in self._helpers:
            parts.append(
                textwrap.dedent(
                    """\
                    priv fn py_str_all_bytes(s: str, pred: |u8| -> bool) -> bool {
                        if s.is_empty() {
                            return false
                        }
                        for i in 0u64..s.len() {
                            if !pred(s.byte(i)) {
                                return false
                            }
                        }
                        return true
                    }"""
                )
            )

        if "py_trap" in self._helpers:
            parts.append(
                textwrap.dedent(
                    """\
                    priv fn py_trap<T>() -> T {
                        assert false
                        return py_trap()
                    }"""
                )
            )

        if "py_slice_contains" in self._helpers:
            parts.append(
                textwrap.dedent(
                    """\
                    priv fn py_slice_contains<T: std.Eq>(xs: [T], target: T) -> bool {
                        for x in xs {
                            if x == target {
                                return true
                            }
                        }
                        return false
                    }"""
                )
            )

        if "py_map_get" in self._helpers:
            parts.append(
                textwrap.dedent(
                    """\
                    priv fn py_map_get<K: std.Eq + std.Hash, V: std.Clone>(m: Map<K, V>, k: K) -> V {
                        return match m.get_cloned(k) {
                            .Some(v) => v,
                            .None => py_trap(),
                        }
                    }"""
                )
            )

        return "\n\n".join(parts) + "\n"

    # ── Spec / Contract Helpers (CHECKER.pre/post/invariant, py2many.smt) ──

    @staticmethod
    def _checker_attr(test, attr: str) -> bool:
        """True when *test* is ``CHECKER.<attr>``, ``<attr>``, or ``smt_<attr>``."""
        if (
            isinstance(test, ast.Attribute)
            and isinstance(test.value, ast.Name)
            and test.value.id == "CHECKER"
            and test.attr == attr
        ):
            return True
        if isinstance(test, ast.Name) and test.id in (attr, f"smt_{attr}"):
            return True
        return False

    def _visit_contract_expr(
        self, expr, var_map: Optional[Dict[str, str]] = None
    ) -> str:
        saved_in = self._in_contract_expr
        saved_map = self._contract_var_map
        self._in_contract_expr = True
        self._contract_var_map = dict(var_map) if var_map else {}
        try:
            return self.visit(expr)
        finally:
            self._in_contract_expr = saved_in
            self._contract_var_map = saved_map

    def _strip_nested_checker(self, node):
        if isinstance(node, ast.If):
            if (
                isinstance(node.test, ast.Attribute)
                and isinstance(node.test.value, ast.Name)
                and node.test.value.id == "CHECKER"
            ):
                return None
            node.body = [
                c
                for s in node.body
                for c in [self._strip_nested_checker(s)]
                if c is not None
            ]
            node.orelse = [
                c
                for s in node.orelse
                for c in [self._strip_nested_checker(s)]
                if c is not None
            ]
        elif isinstance(node, (ast.While, ast.For)):
            node.body = [
                c
                for s in node.body
                for c in [self._strip_nested_checker(s)]
                if c is not None
            ]
        return node

    def _extract_contracts(
        self, node: ast.FunctionDef
    ) -> Tuple[List[str], List[str], List[ast.stmt]]:
        """Extract `requires` (pre) and `ensures` (post) predicates from a function body."""
        pre_conds: List[str] = []
        post_conds: List[str] = []
        body: List[ast.stmt] = []
        for stmt in node.body:
            if isinstance(stmt, ast.If) and self._checker_attr(stmt.test, "pre"):
                for inner in stmt.body:
                    if isinstance(inner, ast.Expr):
                        pre_conds.append(self._visit_contract_expr(inner.value))
                continue
            if isinstance(stmt, ast.If) and self._checker_attr(stmt.test, "post"):
                for inner in stmt.body:
                    if isinstance(inner, ast.Expr):
                        post_conds.append(
                            self._visit_contract_expr(inner.value, {"result": "r"})
                        )
                continue
            cleaned = self._strip_nested_checker(stmt)
            if cleaned is not None:
                body.append(cleaned)
        return pre_conds, post_conds, body

    def _extract_invariants(
        self, node: ast.ClassDef, field_names: List[str]
    ) -> Tuple[List[str], List[str]]:
        """Extract class invariant expressions from `if CHECKER.invariant:` / `if invariant:`.

        Returns ``(field_preds, qualified_preds)`` where:
        - ``field_preds`` uses bare field names (for `ClassName.new(fields...)`)
        - ``qualified_preds`` uses ``__SELF__.<field>`` placeholder (for methods' `this.` / `r.`)
        """
        field_preds: List[str] = []
        qualified_preds: List[str] = []
        field_set = set(field_names)

        def _qualify(expr_node, strip_names: Set[str]) -> Tuple[str, str]:
            # Build bare-field form and __SELF__-qualified form
            bare_map = {name: "" for name in strip_names}
            bare = self._visit_invariant_expr(
                expr_node, field_set, strip_names, prefix=""
            )
            qual = self._visit_invariant_expr(
                expr_node, field_set, strip_names, prefix="__SELF__."
            )
            _ = bare_map
            return bare, qual

        for stmt in node.body:
            if not (
                isinstance(stmt, ast.If) and self._checker_attr(stmt.test, "invariant")
            ):
                continue
            for inner in stmt.body:
                if isinstance(inner, ast.FunctionDef):
                    ret = inner.body[-1] if inner.body else None
                    if isinstance(ret, ast.Return) and ret.value is not None:
                        strip_names = {node.name}
                        if inner.args.args:
                            strip_names.add(inner.args.args[0].arg)
                        bare, qual = _qualify(ret.value, strip_names)
                        field_preds.append(bare)
                        qualified_preds.append(qual)
                elif isinstance(inner, ast.Expr):
                    bare, qual = _qualify(inner.value, {node.name, "self", "cls"})
                    field_preds.append(bare)
                    qualified_preds.append(qual)

        return field_preds, qualified_preds

    def _visit_invariant_expr(
        self, node, field_set: Set[str], strip_names: Set[str], prefix: str
    ) -> str:
        """Visit an invariant AST expression, replacing field refs with `prefix + field`."""
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            if node.value.id in strip_names:
                return f"{prefix}{node.attr}"
        if isinstance(node, ast.Name):
            if node.id in field_set:
                return f"{prefix}{node.id}"
            return self.visit(node)
        if isinstance(node, ast.Compare):
            parts = []
            lhs = node.left
            for op_node, rhs in zip(node.ops, node.comparators):
                l_str = self._visit_invariant_expr(lhs, field_set, strip_names, prefix)
                r_str = self._visit_invariant_expr(rhs, field_set, strip_names, prefix)
                op_str = self.visit(op_node)
                parts.append(f"{l_str} {op_str} {r_str}")
                lhs = rhs
            return " && ".join(parts)
        if isinstance(node, ast.BoolOp):
            op_str = " && " if isinstance(node.op, ast.And) else " || "
            return (
                "("
                + op_str.join(
                    self._visit_invariant_expr(v, field_set, strip_names, prefix)
                    for v in node.values
                )
                + ")"
            )
        if isinstance(node, ast.BinOp):
            l_str = self._visit_invariant_expr(
                node.left, field_set, strip_names, prefix
            )
            r_str = self._visit_invariant_expr(
                node.right, field_set, strip_names, prefix
            )
            op_str = self.visit(node.op)
            return f"({l_str} {op_str} {r_str})"
        if isinstance(node, ast.UnaryOp):
            op_str = self.visit(node.op)
            operand = self._visit_invariant_expr(
                node.operand, field_set, strip_names, prefix
            )
            return f"{op_str}({operand})"
        return self.visit(node)

    def _dependent_alias_info(self, value_node):
        """If *value_node* is `Annotated[T, lambda x: ...]` or `DependentType(T, lambda x: ...)`,
        return ``(base_type_name, lambda_param_name, lambda_body_node)``, else None."""
        # Annotated[T, lambda x: ...]
        if (
            isinstance(value_node, ast.Subscript)
            and get_id(value_node.value) == "Annotated"
            and isinstance(value_node.slice, ast.Tuple)
            and len(value_node.slice.elts) >= 2
        ):
            base_node, pred_node = value_node.slice.elts[0], value_node.slice.elts[1]
            if isinstance(pred_node, ast.Lambda) and pred_node.args.args:
                return (
                    self._typename_from_type_node(base_node),
                    pred_node.args.args[0].arg,
                    pred_node.body,
                )
        # DependentType(T, lambda x: ...)
        if (
            isinstance(value_node, ast.Call)
            and get_id(value_node.func) == "DependentType"
            and len(value_node.args) == 2
        ):
            base_node, pred_node = value_node.args[0], value_node.args[1]
            if isinstance(pred_node, ast.Lambda) and pred_node.args.args:
                return (
                    self._typename_from_type_node(base_node),
                    pred_node.args.args[0].arg,
                    pred_node.body,
                )
        return None

    # ── Core AST Visitors ─────────────────────────────────────────────────

    def visit_Expr(self, node) -> str:
        if isinstance(node.value, ast.Constant):
            return ""
        expression = self.visit(node.value)
        if not expression:
            return ""
        return expression

    def visit_Pass(self, node) -> str:
        return ""

    def visit_FunctionDef(self, node) -> str:
        # Handle @theorem / @lemma -> Blood `test` block
        decor_names = {get_id(d) for d in node.decorator_list}
        if "theorem" in decor_names or "lemma" in decor_names:
            pre_conds, post_conds, fn_body = self._extract_contracts(node)
            if (
                len(fn_body) == 1
                and isinstance(fn_body[0], ast.Return)
                and fn_body[0].value is not None
            ):
                expr = self.visit(fn_body[0].value)
                return f'test "{node.name}" {{\n    assert {expr}\n}}'
            body_str = "\n".join(s for s in (self.visit(n) for n in fn_body) if s)
            return f'test "{node.name}" {{\n{_indent_block(body_str)}\n}}'

        is_python_main = getattr(node, "python_main", False) or (
            node.name == "main" and self._current_class is None
        )
        saved_in_main = self._in_main
        saved_fn_name = self._current_fn_name
        self._in_main = is_python_main
        self._current_fn_name = (
            f"{self._current_class}.{node.name}" if self._current_class else node.name
        )

        # Extract requires/ensures from CHECKER.pre / CHECKER.post
        pre_conds, post_conds, fn_body = self._extract_contracts(node)

        typenames, args = self.visit(node.args)
        args_list = []
        has_self = False
        self_type = getattr(node, "self_type", None) or self._current_class
        if args and args[0] == "self":
            has_self = True
            del typenames[0]
            del args[0]
            if self_type:
                if _mutates_self(node) and not post_conds:
                    args_list.append(f"mut this: {self_type}")
                else:
                    args_list.append(f"this: {self_type}")

        mut_in_place = _param_mutated_in_place(node)
        reassigned = _param_reassigned(node)
        shadow_stmts = []

        typedecls = []
        index = 0
        for typename, arg in zip(typenames, args):
            if typename == "T":
                typename = f"T{index}"
                typedecls.append(typename)
                index += 1
            if arg in mut_in_place:
                args_list.append(f"mut {arg}: {typename}")
            else:
                args_list.append(f"{arg}: {typename}")
                if arg in reassigned:
                    shadow_stmts.append(f"let {arg} = {arg}")

        # Determine return type
        return_type_name = None
        return_type = ""
        if node.returns:
            typename = self._typename_from_annotation(node, attr="returns")
            if typename and typename != "_":
                return_type_name = typename
                return_type = f" -> {typename}"
        elif not is_python_main and not is_void_function(node):
            # Try inferring return type from return statements
            inferred_ret = self._infer_return_type(fn_body)
            if inferred_ret:
                return_type_name = inferred_ret
                return_type = f" -> {inferred_ret}"
            else:
                return_type = " -> RT"
                typedecls.append("RT")

        if return_type_name:
            self._fn_return_types[self._current_fn_name] = return_type_name
            self._fn_return_types[node.name] = return_type_name

        # Attach class invariants to methods
        if has_self and self_type and self_type in self._class_invariants:
            _, qual_invs = self._class_invariants[self_type]
            for q in qual_invs:
                pre_conds.insert(0, q.replace("__SELF__.", "this."))
            if return_type_name == self_type:
                for q in qual_invs:
                    post_conds.insert(0, q.replace("__SELF__.", "r."))

        # Visit body statements
        body_lines = list(shadow_stmts)
        for n in fn_body:
            rendered = self.visit(n)
            if rendered and rendered.strip():
                body_lines.append(rendered)
        body = "\n".join(body_lines)

        # Determine effects (`needs`)
        qualname = self._current_fn_name
        fn_needs = sorted(self._fn_needs.get(qualname, set()))
        needs_clause = ""
        if is_python_main:
            # main provides std.sys.Host internally for Stdio/Env/Fs
            host_services = {"std.sys.Stdio", "std.sys.Env", "std.sys.Fs"}
            uses_host = (
                bool(set(fn_needs) & host_services)
                or self._uses_print
                or self._uses_argv
            )
            extra_needs = [s for s in fn_needs if s not in host_services]
            if extra_needs:
                needs_clause = f" needs {{ {', '.join(extra_needs)} }}"
            if self._main_returns_u8:
                return_type = " -> u8"
                body = f"{body}\nreturn 0u8" if body else "return 0u8"
            if uses_host:
                body = f"provide {{ std.sys.Host }} {{\n{_indent_block(body)}\n}}"
        else:
            if fn_needs:
                needs_clause = f" needs {{ {', '.join(fn_needs)} }}"

        # Build contract clauses (`requires` / `ensures`)
        contract_clauses = ""
        if pre_conds:
            contract_clauses += f"\n    requires {' && '.join(pre_conds)}"
        if post_conds:
            post_expr = " && ".join(post_conds)
            binder = "r" if re.search(r"\br\b", post_expr) else "_"
            contract_clauses += f"\n    ensures {{ {binder} => {post_expr} }}"

        template = f"<{', '.join(typedecls)}>" if typedecls else ""
        safe_name = node.name + "_" if node.name in self._keywords else node.name
        fn_display_name = (
            f"{self_type}.{safe_name}" if (has_self and self_type) else safe_name
        )
        args_str = ", ".join(args_list)
        signature = f"pub fn {fn_display_name}{template}({args_str}){return_type}{needs_clause}{contract_clauses}"

        self._in_main = saved_in_main
        self._current_fn_name = saved_fn_name

        brace_sep = "\n" if contract_clauses else " "
        if body.strip():
            return f"{signature}{brace_sep}{{\n{_indent_block(body)}\n}}"
        return f"{signature}{brace_sep}{{}}"

    def _infer_return_type(self, stmts) -> Optional[str]:
        """Fallback return type inference when Python annotation is missing."""
        for s in stmts:
            for sub in ast.walk(s):
                if isinstance(sub, ast.Return) and sub.value is not None:
                    t = self._typename_from_annotation(sub.value)
                    if t and t != "_":
                        return t
                    if isinstance(sub.value, ast.Constant):
                        v = sub.value.value
                        if isinstance(v, bool):
                            return "bool"
                        if isinstance(v, int):
                            return "i32"
                        if isinstance(v, float):
                            return "f64"
                        if isinstance(v, str):
                            return "str"
                    if isinstance(sub.value, ast.Compare):
                        return "bool"
                    if isinstance(sub.value, ast.Call):
                        fid = get_id(sub.value.func)
                        if fid and fid in self._fn_return_types:
                            return self._fn_return_types[fid]
                        if isinstance(sub.value.func, ast.Attribute):
                            attr = sub.value.func.attr
                            if attr in self._fn_return_types:
                                return self._fn_return_types[attr]
                    if isinstance(sub.value, ast.Subscript):
                        # e.g. CODES[key] where CODES is Dict[K, V]
                        self._typename_from_annotation(sub.value.value)
                        ct = getattr(sub.value.value, "container_type", None)
                        if ct is None and hasattr(sub.value.value, "annotation"):
                            ct = getattr(
                                sub.value.value.annotation, "container_type", None
                            )
                        if (
                            ct
                            and ct[0] == "Map"
                            and isinstance(ct[1], list)
                            and len(ct[1]) == 2
                        ):
                            return ct[1][1]
                        if ct and ct[0] == "Vec":
                            return ct[1]
        return None

    def visit_arg(self, node):
        id = get_id(node)
        if id == "self":
            return (None, "self")
        if id in self._keywords:
            id = id + "_"
        typename = "T"
        if node.annotation:
            typename = self._typename_from_annotation(node)
            typename = map_type(typename)
        return (typename, id)

    def visit_Return(self, node) -> str:
        fndef = None
        for scope in getattr(node, "scopes", []):
            if isinstance(scope, ast.FunctionDef):
                fndef = scope
                break
        if node.value is not None:
            if isinstance(node.value, ast.Name) and node.value.id == "self":
                return "return this"
            ret = self.visit(node.value)
            # If returning a borrowed/mut container param by value, clone it
            if fndef and isinstance(node.value, ast.Name):
                param_names = {a.arg for a in fndef.args.args}
                if node.value.id in param_names:
                    ann_type = self._typename_from_annotation(node.value)
                    if (
                        ann_type
                        and ann_type not in BLOOD_COPY_TYPES
                        and ann_type != "_"
                    ):
                        if (
                            ann_type not in self._copy_structs
                            and ann_type not in self._dependent_types
                        ):
                            ret = f"{ret}.clone()"
            if fndef and fndef.returns:
                return_type = self._typename_from_annotation(fndef, attr="returns")
                value_type = self._typename_from_annotation(node.value)
                if not value_type or value_type == "_":
                    value_type = get_inferred_blood_type(node.value)
                if (
                    return_type != value_type
                    and value_type is not None
                    and value_type != "_"
                    and return_type in BLOOD_NUMERIC_TYPES
                    and value_type in BLOOD_NUMERIC_TYPES
                    and return_type not in self._dependent_types
                ):
                    ret = blood_cast(ret, return_type, value_type)
            return f"return {ret}"
        return "return"

    def visit_Name(self, node) -> str:
        if self._in_contract_expr and node.id in self._contract_var_map:
            return self._contract_var_map[node.id]
        if node.id == "None":
            return ".None"
        if node.id == "self":
            return "this"
        if node.id in self._global_fn_vars:
            return f"{node.id}()"
        return super().visit_Name(node)

    def visit_NameConstant(self, node) -> str:
        if node.value is True:
            return "true"
        if node.value is False:
            return "false"
        if node.value is None:
            return ".None"
        return super().visit_NameConstant(node)

    def visit_Constant(self, node) -> str:
        if isinstance(node.value, bool):
            return "true" if node.value else "false"
        if node.value is None:
            return ".None"
        if isinstance(node.value, str):
            return self.visit_Str(node)
        if isinstance(node.value, bytes):
            return self.visit_Bytes(node)
        return super().visit_Constant(node)

    def visit_Str(self, node) -> str:
        escaped = _escape_blood_interp_str(node.value)
        return f'"{escaped}"'

    def visit_JoinedStr(self, node) -> str:
        parts = []
        for v in node.values:
            if isinstance(v, ast.Constant) and isinstance(v.value, str):
                parts.append(_escape_blood_interp_str(v.value))
            elif isinstance(v, ast.FormattedValue):
                parts.append(f"${{{self.visit(v.value)}}}")
            else:
                parts.append(f"${{{self.visit(v)}}}")
        return '"' + "".join(parts) + '"'

    def visit_Bytes(self, node) -> str:
        raw = self._get_bytes(node)
        elts = ", ".join(f"{b}u8" for b in raw)
        return f"[{elts}]"

    def visit_Lambda(self, node) -> str:
        typenames, args = self.visit(node.args)
        # Try to get parameter types from enclosing AnnAssign Callable annotation
        param_strs = []
        for t, a in zip(typenames, args):
            if t and t not in ("T", "_"):
                param_strs.append(f"{a}: {t}")
            else:
                param_strs.append(f"{a}: i32")
        body = self.visit(node.body)
        ret_type = self._typename_from_annotation(node.body)
        if not ret_type or ret_type == "_":
            ret_type = "i32"
        return f"{{ ({', '.join(param_strs)}) -> {ret_type} => {body} }}"

    def visit_Attribute(self, node) -> str:
        attr = node.attr
        if attr in self._keywords:
            attr = attr + "_"

        value_id = self.visit(node.value)

        if value_id == "sys" and attr == "argv":
            self._uses_argv = True
            return "py_argv()"

        if is_list(node.value) and node.attr == "append":
            attr = "push"

        if not value_id:
            value_id = ""

        # Blood uses `.` for module/type/enum paths too (never `::`)
        ret = f"{value_id}.{attr}"
        if ret in self._attr_dispatch_table:
            return self._attr_dispatch_table[ret](self, node, value_id, attr)
        return ret

    def _visit_str_method(self, node) -> Optional[str]:
        attr = node.func.attr
        obj = self.visit(node.func.value)
        args = [self.visit(a) for a in node.args]

        easy = _STR_METHODS.get(attr)
        if easy is not None:
            return f"{easy}({obj})"

        if attr == "split":
            if args:
                return f"std.text.split({obj}, {args[0]})"
            return f"std.text.split_whitespace({obj})"
        if attr == "replace" and len(args) == 2:
            return f"std.text.replace({obj}, {args[0]}, {args[1]})"
        if attr == "find" and len(args) == 1:
            return f"(try {{ std.text.find({obj}, {args[0]})?.to_i32() }} catch {{ _ => -1 }})"
        if attr == "startswith" and len(args) == 1:
            return f"std.text.starts_with({obj}, {args[0]})"
        if attr == "endswith" and len(args) == 1:
            return f"std.text.ends_with({obj}, {args[0]})"
        if attr == "join" and len(args) == 1:
            return f"std.text.join({args[0]}, {obj})"
        if attr == "capitalize":
            self._helpers.add("py_str_capitalize")
            return f"py_str_capitalize({obj})"

        if attr in _STR_PREDICATES:
            self._helpers.add("py_str_all_bytes")
            pred = _STR_PREDICATES[attr]
            if pred is not None:
                return f"py_str_all_bytes({obj}, {{ b => {pred}(b) }})"
            # isalnum
            return f"py_str_all_bytes({obj}, {{ b => std.text.is_ascii_alpha(b) || std.text.is_ascii_digit(b) }})"
        return None

    def _visit_ord_call(self, node) -> Optional[str]:
        func = node.func
        if not (isinstance(func, ast.Name) and func.id == "ord"):
            return None
        if len(node.args) != 1 or node.keywords:
            return None
        arg = node.args[0]
        if (
            isinstance(arg, ast.Constant)
            and isinstance(arg.value, str)
            and len(arg.value) == 1
        ):
            return str(ord(arg.value))
        return None

    def _visit_sealed_call(self, node) -> Optional[str]:
        func = node.func
        if not (isinstance(func, ast.Attribute) and isinstance(func.value, ast.Name)):
            return None
        cls_name = get_id(func.value)
        if cls_name not in self._sealed_classes:
            return None
        scopes = getattr(node, "scopes", None)
        clsdef = scopes.find(cls_name) if scopes else None
        if not isinstance(clsdef, ast.ClassDef):
            return None
        variants = getattr(clsdef, "declarations_with_defaults", {}) or {}
        if func.attr not in variants:
            return None
        typename_entry = variants[func.attr]
        typename = typename_entry[0] if typename_entry is not None else None
        is_unit = typename is None or typename == "_"

        if is_unit and not node.args and not node.keywords:
            return f"{cls_name}.{func.attr}"

        # Default payload fill (e.g. Token.PLUS() where PLUS: int = '+')
        if not node.args and not node.keywords and not is_unit:
            for stmt in clsdef.body:
                if (
                    isinstance(stmt, ast.AnnAssign)
                    and getattr(stmt.target, "id", None) == func.attr
                    and stmt.value is not None
                ):
                    default = stmt.value
                    if isinstance(default, ast.Constant):
                        v = default.value
                        if isinstance(v, str) and len(v) == 1:
                            return f"{cls_name}.{func.attr}({ord(v)})"
                        if isinstance(v, int) and not isinstance(v, bool):
                            return f"{cls_name}.{func.attr}({v})"
                    elif (
                        isinstance(default, ast.Call)
                        and isinstance(default.func, ast.Name)
                        and default.func.id == "ord"
                        and len(default.args) == 1
                        and isinstance(default.args[0], ast.Constant)
                        and isinstance(default.args[0].value, str)
                        and len(default.args[0].value) == 1
                    ):
                        return f"{cls_name}.{func.attr}({ord(default.args[0].value)})"

        # Tuple variant or single-payload variant
        inners = self._parse_tuple_typename(typename)
        if inners is not None and len(node.args) == len(inners):
            vargs = []
            for arg_node, inner in zip(node.args, inners):
                arg = self.visit(arg_node)
                if inner in self._sealed_classes:
                    arg = f"Box.new({arg}.clone())"
                elif inner == "str":
                    arg = f"{arg}.clone()" if isinstance(arg_node, ast.Name) else arg
                vargs.append(arg)
            return f"{cls_name}.{func.attr}({', '.join(vargs)})"

        if len(node.args) == 1:
            arg_node = node.args[0]
            arg = self.visit(arg_node)
            if typename in self._sealed_classes:
                arg = f"Box.new({arg}.clone())"
            return f"{cls_name}.{func.attr}({arg})"
        return None

    def _visit_struct_literal(self, node, fname: str, fndef: ast.ClassDef) -> str:
        if not hasattr(fndef, "declarations"):
            raise AstClassUsedBeforeDeclaration(fndef, node)
        # If class has invariants, call its checked constructor `ClassName.new(...)`
        if fname in self._class_invariants:
            vargs = [self.visit(a) for a in node.args]
            if node.keywords:
                kw_map = {kw.arg: self.visit(kw.value) for kw in node.keywords}
                for decl in fndef.declarations.keys():
                    if decl in kw_map:
                        vargs.append(kw_map[decl])
            return f"{fname}.new({', '.join(vargs)})"

        vargs = []
        if node.args:
            for arg, decl in zip(node.args, fndef.declarations.keys()):
                arg_str = self.visit(arg)
                field_name = decl + "_" if decl in self._keywords else decl
                field_typename = fndef.declarations.get(decl)
                if field_typename in self._sealed_classes:
                    arg_str = f"Box.new({arg_str}.clone())"
                vargs.append(f"{field_name}: {arg_str}")
        if node.keywords:
            for kw in node.keywords:
                value = self.visit(kw.value)
                field_name = kw.arg + "_" if kw.arg in self._keywords else kw.arg
                vargs.append(f"{field_name}: {value}")
        if not vargs:
            return f"{fname} {{}}"
        return f"{fname} {{ {', '.join(vargs)} }}"

    def visit_Call(self, node) -> str:
        ord_call = self._visit_ord_call(node)
        if ord_call is not None:
            return ord_call

        sealed_call = self._visit_sealed_call(node)
        if sealed_call is not None:
            return sealed_call

        # String methods
        if (
            isinstance(node.func, ast.Attribute)
            and (node.func.attr in _STR_METHODS or node.func.attr in _STR_PREDICATES)
            and not is_list(node.func.value)
        ):
            ret = self._visit_str_method(node)
            if ret is not None:
                return ret

        fname = self.visit(node.func)
        fndef = (
            node.scopes.find(fname) if hasattr(node, "scopes") and node.scopes else None
        )

        if isinstance(fndef, ast.ClassDef):
            return self._visit_struct_literal(node, fname, fndef)

        vargs = []
        if node.args:
            vargs += [self.visit(a) for a in node.args]
        if node.keywords:
            vargs += [self.visit(kw.value) for kw in node.keywords]

        # Option.Some(...) from NoneCompareRewriter
        if fname == "Option.Some" and len(vargs) == 1:
            arg0 = vargs[0]
            if (
                node.args
                and isinstance(node.args[0], ast.Constant)
                and isinstance(node.args[0].value, int)
                and not isinstance(node.args[0].value, bool)
            ):
                arg0 = f"{arg0}i32"
            return f"Option.Some({arg0})"

        ret = self._dispatch(node, fname, vargs)
        if ret is not None:
            return ret

        # Pass `mut arg` at call sites when target parameter is `mut`
        mut_flags = self._fn_mut_params.get(fname)
        if mut_flags is None and isinstance(node.func, ast.Attribute):
            # Look up method by suffix if needed
            for k, flags in self._fn_mut_params.items():
                if k.endswith(f".{node.func.attr}"):
                    mut_flags = flags
                    break
        if mut_flags:
            final_args = []
            for idx, varg in enumerate(vargs):
                if idx < len(mut_flags) and mut_flags[idx]:
                    final_args.append(f"mut {varg}")
                else:
                    final_args.append(varg)
            vargs = final_args

        # When calling `.push(x)` on a Vec of non-Copy items (like str), clone if Name
        if (
            isinstance(node.func, ast.Attribute)
            and node.func.attr in ("append", "push")
            and len(node.args) == 1
            and len(vargs) == 1
        ):
            arg_node = node.args[0]
            arg_type = self._typename_from_annotation(arg_node)
            if (
                isinstance(arg_node, ast.Name)
                and arg_type
                and arg_type not in BLOOD_COPY_TYPES
                and arg_type not in self._copy_structs
                and arg_type not in self._dependent_types
                and arg_type != "_"
            ):
                vargs[0] = f"{vargs[0]}.clone()"

        return f"{fname}({', '.join(vargs)})"

    def visit_For(self, node) -> str:
        target = self.visit(node.target)
        # Handle 3-arg range(start, stop, step) with a while loop
        if (
            isinstance(node.iter, ast.Call)
            and get_id(node.iter.func) in ("range", "xrange")
            and len(node.iter.args) == 3
        ):
            start = self.visit(node.iter.args[0])
            stop = self.visit(node.iter.args[1])
            step = self.visit(node.iter.args[2])
            body_stmts = [s for s in (self.visit(c) for c in node.body) if s]
            body_stmts.append(f"{target} = {target} + ({step})")
            body_str = "\n".join(body_stmts)
            # Determine direction if negative constant step
            is_neg = isinstance(node.iter.args[2], ast.UnaryOp) and isinstance(
                node.iter.args[2].op, ast.USub
            )
            cmp_op = ">" if is_neg else "<"
            return (
                f"let {target}: i32 = {start}\n"
                f"while {target} {cmp_op} {stop} {{\n"
                f"{_indent_block(body_str)}\n"
                f"}}"
            )

        # Handle enumerate(xs) -> index loop
        if (
            isinstance(node.iter, ast.Call)
            and get_id(node.iter.func) == "enumerate"
            and isinstance(node.target, ast.Tuple)
            and len(node.target.elts) == 2
        ):
            idx_var = self.visit(node.target.elts[0])
            val_var = self.visit(node.target.elts[1])
            seq = self.visit(node.iter.args[0])
            body_stmts = [
                f"let {idx_var}: i32 = __i.to_i32()",
                f"let {val_var} = {seq}[__i]",
            ]
            body_stmts += [s for s in (self.visit(c) for c in node.body) if s]
            body_str = "\n".join(body_stmts)
            return f"for __i in 0u64..({seq}).len() {{\n{_indent_block(body_str)}\n}}"

        it = self.visit(node.iter)
        body_str = "\n".join(s for s in (self.visit(c) for c in node.body) if s)
        return f"for {target} in {it} {{\n{_indent_block(body_str)}\n}}"

    def visit_While(self, node) -> str:
        test = self.visit(node.test)
        body_str = "\n".join(s for s in (self.visit(c) for c in node.body) if s)
        return f"while {test} {{\n{_indent_block(body_str)}\n}}"

    def visit_If(self, node) -> str:
        test = self.visit(node.test)
        body_str = "\n".join(s for s in (self.visit(c) for c in node.body) if s)
        res = f"if {test} {{\n{_indent_block(body_str)}\n}}"
        if node.orelse:
            if len(node.orelse) == 1 and isinstance(node.orelse[0], ast.If):
                else_str = self.visit(node.orelse[0])
                res += f" else {else_str}"
            else:
                orelse_str = "\n".join(
                    s for s in (self.visit(c) for c in node.orelse) if s
                )
                res += f" else {{\n{_indent_block(orelse_str)}\n}}"
        return res

    def visit_IfExp(self, node) -> str:
        test = self.visit(node.test)
        body = self.visit(node.body)
        orelse = self.visit(node.orelse)
        if (
            isinstance(node.body, ast.Constant)
            and isinstance(node.body.value, int)
            and not isinstance(node.body.value, bool)
            and isinstance(node.orelse, ast.Constant)
            and isinstance(node.orelse.value, int)
            and not isinstance(node.orelse.value, bool)
        ):
            body = f"{body}i32"
        return f"(if {test} {{ {body} }} else {{ {orelse} }})"

    def visit_Break(self, node) -> str:
        return "break"

    def visit_Continue(self, node) -> str:
        return "continue"

    def visit_Assert(self, node) -> str:
        return f"assert {self.visit(node.test)}"

    def visit_Compare(self, node) -> str:
        if len(node.ops) == 1 and isinstance(node.ops[0], (ast.In, ast.NotIn)):
            left = self.visit(node.left)
            right_node = node.comparators[0]
            right = self.visit(right_node)
            neg = "!" if isinstance(node.ops[0], ast.NotIn) else ""

            # Strip `.keys()` on Map since Map.contains(k) checks keys directly
            if right.endswith(".keys()"):
                right = right[:-7]
                return f"{neg}({right}).contains({left})"
            if right.endswith(".values()"):
                return f"{neg}({right}).contains({left})"

            # String substring check: `"a" in s` -> `std.text.contains(s, "a")`
            right_type = self._typename_from_annotation(right_node)
            if right_type == "str":
                return f"{neg}std.text.contains({right}, {left})"

            if isinstance(right_node, ast.List) or (
                isinstance(right_node, ast.Name)
                and right_node.id in self._global_arrays
            ):
                self._helpers.add("py_slice_contains")
                return f"{neg}py_slice_contains({right}, {left})"

            return f"{neg}({right}).contains({left})"

        return super().visit_Compare(node)

    def visit_UnaryOp(self, node) -> str:
        if isinstance(node.op, ast.USub):
            if isinstance(node.operand, ast.Call) or self._is_number(node.operand):
                return f"-{self.visit(node.operand)}"
            return f"-({self.visit(node.operand)})"
        if isinstance(node.op, ast.Not):
            return f"!({self.visit(node.operand)})"
        if isinstance(node.op, ast.Invert):
            return f"~({self.visit(node.operand)})"
        return super().visit_UnaryOp(node)

    def visit_BinOp(self, node) -> str:
        if (
            isinstance(node.left, ast.List)
            and isinstance(node.op, ast.Mult)
            and isinstance(node.right, ast.Constant)
            and isinstance(node.right.value, int)
        ):
            elt = self.visit(node.left.elts[0])
            n = self.visit(node.right)
            return f"Vec.filled({n}u64, {elt})"
        return super().visit_BinOp(node)

    def visit_List(self, node) -> str:
        if not node.elts:
            return "[]"
        elements = [self.visit(e) for e in node.elts]
        # Suffix the first bare integer literal so untyped list literals
        # (like `a in [2, 3]`) satisfy Blood's literal typing rules.
        first = node.elts[0]
        if (
            isinstance(first, ast.Constant)
            and isinstance(first.value, int)
            and not isinstance(first.value, bool)
            and not any(elements[0].endswith(t) for t in BLOOD_INT_TYPES)
        ):
            elem_type = "i32"
            ct = getattr(node, "container_type", None)
            if ct is None and hasattr(node, "annotation"):
                ct = getattr(node.annotation, "container_type", None)
            if ct and ct[0] == "Vec" and ct[1] in BLOOD_INT_TYPES:
                elem_type = ct[1]
            elements[0] = f"{elements[0]}{elem_type}"
        return f"[{', '.join(elements)}]"

    def _clone_if_owned_move(self, arg_node, arg_str: str) -> str:
        """Clone non-Copy Name arguments passed into move sinks (Set/Map insert)."""
        if isinstance(arg_node, ast.Name):
            t = self._typename_from_annotation(arg_node)
            if (
                t not in BLOOD_COPY_TYPES
                and t not in self._copy_structs
                and t not in self._dependent_types
            ):
                return f"{arg_str}.clone()"
        return arg_str

    def visit_Set(self, node) -> str:
        if not node.elts:
            return "Set.new()"
        stmts = ["let __s = Set.new()"]
        for e in node.elts:
            v = self._clone_if_owned_move(e, self.visit(e))
            stmts.append(f"__s.insert({v})")
        stmts.append("__s")
        return "{ " + "; ".join(stmts) + " }"

    def visit_Dict(self, node) -> str:
        if not node.keys:
            return "Map.new()"
        stmts = ["let __m = Map.new()"]
        for k_node, v_node in zip(node.keys, node.values):
            if k_node is None:
                continue
            k = self._clone_if_owned_move(k_node, self.visit(k_node))
            v = self._clone_if_owned_move(v_node, self.visit(v_node))
            stmts.append(f"__m.insert({k}, {v})")
        stmts.append("__m")
        return "{ " + "; ".join(stmts) + " }"

    def visit_Tuple(self, node) -> str:
        elts = [self.visit(e) for e in node.elts]
        if hasattr(node, "is_annotation"):
            return ", ".join(elts)
        return f"({', '.join(elts)})"

    def visit_Subscript(self, node) -> str:
        value = self.visit(node.value)
        if hasattr(node, "is_annotation"):
            index = self.visit(node.slice)
            if value in self._container_type_map:
                value = self._container_type_map[value]
            if value == "Tuple":
                return f"({index})"
            return f"{value}<{index}>"

        # Handle slicing `xs[a:b]`
        if isinstance(node.slice, ast.Slice):
            lower = self.visit(node.slice.lower) if node.slice.lower else "0u64"
            if node.slice.lower:
                lower = blood_cast(
                    lower, "u64", self._typename_from_annotation(node.slice.lower)
                )
            upper = (
                blood_cast(
                    self.visit(node.slice.upper),
                    "u64",
                    self._typename_from_annotation(node.slice.upper),
                )
                if node.slice.upper
                else f"({value}).len()"
            )
            val_type = self._typename_from_annotation(node.value)
            if val_type == "str":
                return f"{value}[{lower}..{upper}].to_owned()"
            return f"({value}).slice({lower}, {upper})"

        index_node = self._slice_value(node)
        index = self.visit(index_node)

        self._generic_typename_from_annotation(node.value)
        if not hasattr(node.value, "annotation"):
            try:
                inferred = get_inferred_type(node.value)
            except Exception:
                inferred = None
            if isinstance(inferred, ast.Subscript) and get_id(inferred.value) in (
                "List",
                "Dict",
            ):
                node.value.annotation = inferred
                self._generic_typename_from_annotation(node.value)

        value_type = (
            getattr(node.value.annotation, "generic_container_type", None)
            if hasattr(node.value, "annotation")
            else None
        )
        is_dict = value_type is not None and value_type[0] in ("Dict", "dict")
        if is_dict:
            self._helpers.add("py_map_get")
            self._helpers.add("py_trap")
            return f"py_map_get({value}, {index})"

        # Tuple indexing with constant int -> `.0`, `.1`
        if value_type is not None and value_type[0] == "Tuple":
            return f"{value}.{index}"

        # List / Vec / Array indexing requires u64 in Blood
        idx_type = self._typename_from_annotation(index_node)
        if (
            isinstance(index_node, ast.Constant)
            and isinstance(index_node.value, int)
            and not isinstance(index_node.value, bool)
            and index_node.value >= 0
        ):
            index = f"{index_node.value}u64"
        elif idx_type != "u64":
            index = blood_cast(index, "u64", idx_type)
        return f"{value}[{index}]"

    def visit_GeneratorExp(self, node) -> str:
        elt = self.visit(node.elt)
        gen = node.generators[0]
        target = self.visit(gen.target)
        it = self.visit(gen.iter)
        if gen.ifs:
            cond = " && ".join(self.visit(c) for c in gen.ifs)
            return f"[{elt} for {target} in {it} if {cond}]"
        return f"[{elt} for {target} in {it}]"

    def visit_ListComp(self, node) -> str:
        return self.visit_GeneratorExp(node)

    def _needs_cast(self, left, right) -> bool:
        if not hasattr(left, "annotation") or not hasattr(right, "annotation"):
            return False
        left_type = self._typename_from_annotation(left)
        get_inferred_blood_type(right)
        right_type = self._typename_from_annotation(right)
        return (
            left_type != right_type
            and left_type != self._default_type
            and left_type in BLOOD_NUMERIC_TYPES
            and right_type in BLOOD_NUMERIC_TYPES
            and left_type not in self._dependent_types
        )

    def visit_AnnAssign(self, node) -> str:
        target_str = self.visit(node.target)
        # Handle Callable[[A, B], R] directly before _typename_from_annotation
        if (
            isinstance(node.annotation, ast.Subscript)
            and get_id(node.annotation.value) == "Callable"
            and isinstance(node.annotation.slice, ast.Tuple)
            and len(node.annotation.slice.elts) == 2
        ):
            params_node, ret_node = node.annotation.slice.elts
            param_types = (
                [self._typename_from_type_node(p) for p in params_node.elts]
                if isinstance(params_node, ast.List)
                else [self._typename_from_type_node(params_node)]
            )
            ret_type = self._typename_from_type_node(ret_node)
            type_str = f"fn({', '.join(param_types)}) -> {ret_type}"
            if isinstance(node.value, ast.Lambda):
                _, arg_names = self.visit(node.value.args)
                param_str = ", ".join(
                    f"{a}: {t}" for a, t in zip(arg_names, param_types)
                )
                lam_body = self.visit(node.value.body)
                val = f"{{ ({param_str}) -> {ret_type} => {lam_body} }}"
                return f"let {target_str}: {type_str} = {val}"
            val = self.visit(node.value) if node.value is not None else ""
            return f"let {target_str}: {type_str} = {val}"

        type_str = self._typename_from_annotation(node)
        if node.value is None:
            return f"// deferred let {target_str}: {type_str}"

        val = self.visit(node.value)
        if self._needs_cast(node.target, node.value):
            val = blood_cast(val, type_str, self._typename_from_annotation(node.value))

        if is_global(node) or getattr(node, "class_assignment", False):
            return f"pub const {target_str}: {type_str} = {val}"
        if type_str and type_str != "_":
            return f"let {target_str}: {type_str} = {val}"
        return f"let {target_str} = {val}"

    def visit_AugAssign(self, node) -> str:
        target = node.target
        target_str = self.visit(target)
        op = self.visit(node.op)
        value = self.visit(node.value)
        if self._needs_cast(target, node.value):
            target_type = self._typename_from_annotation(target)
            value = blood_cast(
                value, target_type, self._typename_from_annotation(node.value)
            )
        # Blood does not have compound assignment operators (`+=`), use `x = x + y`
        return f"{target_str} = ({target_str} {op} {value})"

    def _visit_AssignOne(self, node, target) -> str:
        is_glob = is_global(node) or getattr(node, "class_assignment", False)

        # Dependent / refinement type aliases:
        #   Uid = Annotated[int, lambda uid: 0 < uid < 1000]
        #   SmallUid = DependentType(int, lambda x: x > 0 and x < 1000)
        if isinstance(target, ast.Name) and is_glob:
            dep_info = self._dependent_alias_info(node.value)
            if dep_info is not None:
                blood_base, param_name, pred_body = dep_info
                tname = self.visit(target)
                pred_str = self._visit_contract_expr(pred_body, {param_name: "self"})
                self._dependent_types[tname] = blood_base
                return textwrap.dedent(
                    f"""\
                    pub type {tname} = {blood_base} where {pred_str}

                    impl std.Show for {tname} {{
                        fn show(x: {tname}, mut s: str) {{
                            let v: {blood_base} = x
                            s.push("$v")
                        }}
                    }}"""
                )
            base_type = InferTypesTransformer._dependent_alias_base(node.value)
            if base_type is not None:
                blood_base = self._map_type(base_type)
                tname = self.visit(target)
                return f"pub type {tname} = {blood_base}"

        if isinstance(target, (ast.Subscript, ast.Attribute)):
            # Dict item assignment: d[k] = v -> d.insert(k, v)
            if isinstance(target, ast.Subscript):
                self._generic_typename_from_annotation(target.value)
                vt = (
                    getattr(target.value.annotation, "generic_container_type", None)
                    if hasattr(target.value, "annotation")
                    else None
                )
                if vt and vt[0] in ("Dict", "dict"):
                    d = self.visit(target.value)
                    k = self.visit(self._slice_value(target))
                    v = self.visit(node.value)
                    return f"{d}.insert({k}, {v})"
            t_str = self.visit(target)
            v_str = self.visit(node.value)
            return f"{t_str} = {v_str}"

        definition = node.scopes.parent_scopes.find(get_id(target))
        if definition is None:
            definition = node.scopes.find(get_id(target))

        if (
            isinstance(target, ast.Name)
            and definition is not None
            and defined_before(definition, node)
        ):
            target_str = self.visit(target)
            value = self.visit(node.value)
            if self._needs_cast(target, node.value):
                target_type = self._typename_from_annotation(target)
                value = blood_cast(
                    value, target_type, self._typename_from_annotation(node.value)
                )
            return f"{target_str} = {value}"

        if is_glob:
            target_str = self.visit(target)
            if isinstance(node.value, ast.List):
                count = len(node.value.elts)
                value = self.visit(node.value)
                self._typename_from_annotation(node.value)
                elem_type = "_"
                if hasattr(node.value, "container_type"):
                    _, elem_type = node.value.container_type
                self._global_arrays.add(target_str)
                return f"pub const {target_str}: [{elem_type}; {count}] = {value}"
            if isinstance(node.value, (ast.Set, ast.Dict)):
                # Heap containers can't be `const` in Blood; emit a helper fn
                value = self.visit(node.value)
                typename = self._typename_from_annotation(node.value)
                self._global_fn_vars.add(target_str)
                return (
                    f"priv fn {target_str}() -> {typename} {{\n    return {value}\n}}"
                )
            typename = self._typename_from_annotation(target)
            value = self.visit(node.value)
            if typename and typename != "_":
                return f"pub const {target_str}: {typename} = {value}"
            return f"pub const {target_str} = {value}"

        # Stored closure without explicit Callable annotation needs `fn(...) -> ...`
        if isinstance(node.value, ast.Lambda):
            target_str = self.visit(target)
            typenames, arg_names = self.visit(node.value.args)
            param_types = [t if t and t not in ("T", "_") else "i32" for t in typenames]
            ret_type = self._typename_from_annotation(node.value.body)
            if not ret_type or ret_type == "_":
                ret_type = "i32"
            param_str = ", ".join(f"{a}: {t}" for a, t in zip(arg_names, param_types))
            lam_body = self.visit(node.value.body)
            return (
                f"let {target_str}: fn({', '.join(param_types)}) -> {ret_type} = "
                f"{{ ({param_str}) -> {ret_type} => {lam_body} }}"
            )

        typename = self._typename_from_annotation(target)
        target_str = self.visit(target)
        value = self.visit(node.value)
        if self._needs_cast(target, node.value):
            value = blood_cast(
                value, typename, self._typename_from_annotation(node.value)
            )
        # Omit redundant type when it's `_` or `Callable` unknown
        if typename and typename != "_" and "Any" not in typename:
            return f"let {target_str}: {typename} = {value}"
        return f"let {target_str} = {value}"

    def visit_Assign(self, node) -> str:
        # Handle tuple swap `a, b = b, a` cleanly using a temp variable
        if (
            len(node.targets) == 1
            and isinstance(node.targets[0], ast.Tuple)
            and isinstance(node.value, ast.Tuple)
            and len(node.targets[0].elts) == len(node.value.elts)
        ):
            lhs_elts = [self.visit(e) for e in node.targets[0].elts]
            rhs_elts = []
            for e in node.value.elts:
                r = self.visit(e)
                if (
                    isinstance(e, ast.Constant)
                    and isinstance(e.value, int)
                    and not isinstance(e.value, bool)
                ):
                    r = f"{r}i32"
                rhs_elts.append(r)
            stmts = [f"let __tmp_{i} = {r}" for i, r in enumerate(rhs_elts)]
            for i, (t_node, l_str) in enumerate(zip(node.targets[0].elts, lhs_elts)):
                if isinstance(t_node, ast.Name):
                    if t_node.id == "_":
                        stmts.append(f"let _ = __tmp_{i}")
                        continue
                    defn = node.scopes.parent_scopes.find(
                        get_id(t_node)
                    ) or node.scopes.find(get_id(t_node))
                    if defn is not None and defined_before(defn, node):
                        stmts.append(f"{l_str} = __tmp_{i}")
                    else:
                        stmts.append(f"let {l_str} = __tmp_{i}")
                else:
                    stmts.append(f"{l_str} = __tmp_{i}")
            return "\n".join(stmts)
        return super().visit_Assign(node)

    # ── Classes, Enums, Sealed ADTs ───────────────────────────────────────

    def _parse_tuple_typename(self, typename: str):
        if not isinstance(typename, str):
            return None
        typename = typename.strip()
        if not typename.startswith("Tuple[") or not typename.endswith("]"):
            return None
        inner = typename[6:-1].strip()
        if not inner:
            return []
        parts = [p.strip().strip("'\"") for p in inner.split(",")]
        return [p for p in parts if p]

    def visit_sealed_class(self, node) -> str:
        variants = []
        methods = []
        payload_types = []
        camel_node_name = camel_case(node.name)

        for member, _var in node.class_assignments.items():
            member_id = get_id(member)
            lower_member_id = member_id.lower()
            typename_entry = node.declarations_with_defaults.get(member_id, None)
            typename = typename_entry[0] if typename_entry is not None else None
            is_unit = typename is None or typename == "_"

            if is_unit:
                variants.append(f"    {member_id},")
                pattern = f"{camel_node_name}.{member_id}"
            else:
                tuple_inners = self._parse_tuple_typename(typename)
                if tuple_inners is not None:
                    blood_inners = []
                    for inner in tuple_inners:
                        mapped = map_type(inner)
                        if mapped in self._sealed_classes:
                            mapped = f"Box<{mapped}>"
                        blood_inners.append(mapped)
                        payload_types.append(mapped)
                    variants.append(f"    {member_id}({', '.join(blood_inners)}),")
                    wildcards = ", ".join(["_"] * len(blood_inners))
                    pattern = f"{camel_node_name}.{member_id}({wildcards})"
                    bindings = ", ".join(f"v{i}" for i in range(len(blood_inners)))
                    clones = ", ".join(
                        f"v{i}" if t in BLOOD_COPY_TYPES else f"v{i}.clone()"
                        for i, t in enumerate(blood_inners)
                    )
                    ret_tuple = ", ".join(blood_inners)
                    self._helpers.add("py_trap")
                    methods.append(
                        textwrap.dedent(
                            f"""\
                            pub fn {camel_node_name}.{lower_member_id}(this: {camel_node_name}) -> ({ret_tuple}) {{
                                return match this {{
                                    {camel_node_name}.{member_id}({bindings}) => ({clones}),
                                    _ => py_trap(),
                                }}
                            }}"""
                        )
                    )
                else:
                    mapped = map_type(typename)
                    if mapped in self._sealed_classes:
                        mapped = f"Box<{mapped}>"
                    payload_types.append(mapped)
                    variants.append(f"    {member_id}({mapped}),")
                    pattern = f"{camel_node_name}.{member_id}(_)"
                    val_expr = (
                        "val"
                        if mapped in BLOOD_COPY_TYPES or mapped in self._copy_structs
                        else "val.clone()"
                    )
                    self._helpers.add("py_trap")
                    methods.append(
                        textwrap.dedent(
                            f"""\
                            pub fn {camel_node_name}.{lower_member_id}(this: {camel_node_name}) -> {mapped} {{
                                return match this {{
                                    {camel_node_name}.{member_id}(val) => {val_expr},
                                    _ => py_trap(),
                                }}
                            }}"""
                        )
                    )

            methods.append(
                textwrap.dedent(
                    f"""\
                    pub fn {camel_node_name}.is_{lower_member_id}(this: {camel_node_name}) -> bool {{
                        return this is {pattern}
                    }}"""
                )
            )

        copyable = all(
            t in BLOOD_COPY_TYPES or t in self._copy_structs for t in payload_types
        )
        derive = "@derive(Copy, Eq)\n" if copyable else "@derive(Eq)\n"
        if copyable:
            self._copy_structs.add(camel_node_name)
        enum_def = (
            f"{derive}pub enum {camel_node_name} {{\n" + "\n".join(variants) + "\n}"
        )
        return enum_def + "\n\n" + "\n\n".join(methods)

    def visit_ClassDef(self, node) -> str:
        extractor = DeclarationExtractor(BloodTranspiler())
        extractor.visit(node)
        node.declarations = declarations = extractor.get_declarations()
        node.declarations_with_defaults = extractor.get_declarations_with_defaults()
        node.class_assignments = extractor.class_assignments

        ret = super().visit_ClassDef(node)
        if ret is not None:
            return ret

        decorators = [get_id(d) for d in node.decorator_list]
        if "sealed" in decorators:
            return self.visit_sealed_class(node)

        decorators_cls = [
            class_for_typename(t, None, self._imported_names) for t in decorators
        ]
        for d in decorators_cls:
            if d in CLASS_DISPATCH_TABLE:
                res = CLASS_DISPATCH_TABLE[d](self, node)
                if res is not None:
                    return res

        fields = []
        field_names = []
        field_types = []
        index = 0
        for declaration, typename in declarations.items():
            if typename is None:
                typename = f"ST{index}"
                index += 1
            if typename in self._sealed_classes:
                typename = f"Box<{typename}>"
            field_name = (
                declaration + "_" if declaration in self._keywords else declaration
            )
            fields.append(f"    pub {field_name}: {typename},")
            field_names.append(field_name)
            field_types.append(typename)

        # Extract class invariants if present
        field_invs, qual_invs = self._extract_invariants(node, field_names)
        if field_invs:
            self._class_invariants[node.name] = (field_invs, qual_invs)

        # Determine @derive(Copy, Eq)
        all_copy = all(
            t in BLOOD_COPY_TYPES
            or t in self._copy_structs
            or t in self._dependent_types
            for t in field_types
        )
        if all_copy:
            self._copy_structs.add(node.name)
            derive = "@derive(Copy, Eq)\n"
        else:
            derive = "@derive(Eq)\n"

        if fields:
            struct_def = (
                f"{derive}pub struct {node.name} {{\n" + "\n".join(fields) + "\n}"
            )
        else:
            struct_def = f"{derive}pub struct {node.name} {{}}"

        sections = [struct_def]

        # Emit checked constructor `ClassName.new(...)` if class has invariants
        if field_invs:
            ctor_params = ", ".join(
                f"{n}: {t}" for n, t in zip(field_names, field_types)
            )
            ctor_fields = ", ".join(f"{n}: {n}" for n in field_names)
            req_clause = " && ".join(field_invs)
            ens_clause = " && ".join(q.replace("__SELF__.", "r.") for q in qual_invs)
            ctor = (
                f"pub fn {node.name}.new({ctor_params}) -> {node.name}\n"
                f"    requires {req_clause}\n"
                f"    ensures {{ r => {ens_clause} }}\n"
                f"{{\n"
                f"    return {node.name} {{ {ctor_fields} }}\n"
                f"}}"
            )
            sections.append(ctor)

        saved_cls = self._current_class
        self._current_class = node.name
        for b in node.body:
            if isinstance(b, ast.FunctionDef):
                b.self_type = node.name
                sections.append(self.visit(b))
        self._current_class = saved_cls

        return "\n\n".join(sections)

    def visit_IntEnum(self, node) -> str:
        variants = [f"    {member}," for member in node.class_assignments.keys()]
        self._copy_structs.add(node.name)
        return (
            f"@derive(Copy, Eq, Hash, Show)\n"
            f"pub enum {node.name} {{\n" + "\n".join(variants) + "\n}"
        )

    def visit_IntFlag(self, node) -> str:
        variants = [f"    {member}," for member in node.class_assignments.keys()]
        self._copy_structs.add(node.name)
        return (
            f"@derive(Copy, Eq, Hash, Show)\n"
            f"pub enum {node.name} {{\n" + "\n".join(variants) + "\n}"
        )

    def visit_StrEnum(self, node) -> str:
        variants = [f"    {member}," for member in node.class_assignments.keys()]
        self._copy_structs.add(node.name)
        return (
            f"@derive(Copy, Eq, Hash, Show)\n"
            f"pub enum {node.name} {{\n" + "\n".join(variants) + "\n}"
        )

    # ── Match expressions (spy-ast) ───────────────────────────────────────

    def visit_Match(self, node) -> str:
        subject = self.visit(node.subject)
        arms = []
        has_wildcard = False
        for case in node.cases:
            pattern = case.pattern
            bindings = []
            blood_pat = None
            if isinstance(pattern, ast.MatchClass):
                cls = pattern.cls
                if not (
                    isinstance(cls, ast.Attribute) and isinstance(cls.value, ast.Name)
                ):
                    raise AstNotImplementedError("match pattern", pattern)
                enum_name = self.visit(cls.value)
                variant = cls.attr
                parts = []
                for sub in list(getattr(pattern, "patterns", []) or []):
                    if isinstance(sub, ast.MatchAs) and sub.pattern is None:
                        if sub.name in (None, "_"):
                            parts.append("_")
                        else:
                            parts.append(sub.name)
                            bindings.append(sub.name)
                    else:
                        raise AstNotImplementedError("match pattern binding", sub)
                if len(parts) == 0:
                    # Check if unit variant or payload variant
                    scopes = getattr(node, "scopes", None)
                    clsdef = scopes.find(enum_name) if scopes else None
                    variants_map = (
                        getattr(clsdef, "declarations_with_defaults", {}) or {}
                    )
                    t_entry = variants_map.get(variant)
                    t_val = t_entry[0] if t_entry is not None else None
                    if t_val is None or t_val == "_":
                        blood_pat = f"{enum_name}.{variant}"
                    else:
                        blood_pat = f"{enum_name}.{variant}(_)"
                else:
                    blood_pat = f"{enum_name}.{variant}({', '.join(parts)})"

            if len(case.body) == 1 and isinstance(case.body[0], ast.Expr):
                body = self.visit(case.body[0].value)
            else:
                body = "{ " + "; ".join(self.visit(s) for s in case.body if s) + " }"

            if blood_pat is not None:
                arms.append(f"    {blood_pat} => {body},")
            elif isinstance(pattern, ast.MatchValue):
                arms.append(f"    {self.visit(pattern.value)} => {body},")
            elif isinstance(pattern, ast.MatchAs) and pattern.pattern is None:
                has_wildcard = True
                pname = "_" if pattern.name in (None, "_") else pattern.name
                arms.append(f"    {pname} => {body},")
            else:
                raise AstNotImplementedError("match pattern", pattern)

        if not has_wildcard:
            self._helpers.add("py_trap")
            arms.append("    _ => py_trap(),")
        return f"match {subject} {{\n" + "\n".join(arms) + "\n}"

    # ── Imports & Miscellaneous ───────────────────────────────────────────

    def _import(self, name: str) -> str:
        # Blood has no import statements; std paths are qualified directly.
        return ""

    def _import_from(self, module_name: str, names: List[str], level: int = 0) -> str:
        return ""

    def visit_Delete(self, node) -> str:
        target = self.visit(node.targets[0])
        return f"// del {target}"

    def visit_Global(self, node) -> str:
        return f"// global {', '.join(node.names)}"

    def visit_Raise(self, node) -> str:
        if node.exc is not None:
            return f"// raise {self.visit(node.exc)}"
        return "// raise"

    def visit_Try(self, node, finallybody=None) -> str:
        super().visit_Try(node, finallybody)
        return "// unsupported try block"

    def visit_DictComp(self, node) -> str:
        if self._throw_on_unimplemented:
            raise AstNotImplementedError("DictComp not supported", node)
        return "// unsupported DictComp"
