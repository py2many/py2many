import ast
import functools
import math
import os
import sys
from typing import Callable, Dict, List, Tuple, Union

from py2many.analysis import get_id

from .clike import BLOOD_FLOAT_TYPES, BLOOD_INT_TYPES, blood_cast


def _print_list_elt_type(transpiler, n):
    """If a print arg is a list, return its element type name, else None."""
    transpiler._generic_typename_from_annotation(n)
    ann = getattr(n, "annotation", None)
    gct = getattr(ann, "generic_container_type", None)
    if gct and gct[0] in ("List", "list"):
        return gct[1]
    return None


def _escape_blood_interp_str(s: str) -> str:
    """Escape a Python string literal for embedding inside a Blood double-quoted string."""
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "$":
            out.append("$$")
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\t":
            out.append("\\t")
        elif ch == "\r":
            out.append("\\r")
        else:
            out.append(ch)
    return "".join(out)


class BloodTranspilerPlugins:
    def visit_range(self, node, vargs: List[str]) -> str:
        def _typed_bound(arg_node, arg_str: str) -> str:
            if (
                isinstance(arg_node, ast.Constant)
                and isinstance(arg_node.value, int)
                and not isinstance(arg_node.value, bool)
            ):
                return f"{arg_str}i32"
            return arg_str

        if len(node.args) == 1:
            end = _typed_bound(node.args[0], vargs[0])
            return f"0i32..{end}"
        if len(node.args) == 2:
            start = _typed_bound(node.args[0], vargs[0])
            end = _typed_bound(node.args[1], vargs[1])
            return f"{start}..{end}"
        if len(node.args) == 3:
            # Handled directly in visit_For when step != 1; fallback expression
            start = _typed_bound(node.args[0], vargs[0])
            end = _typed_bound(node.args[1], vargs[1])
            return f"{start}..{end}"
        raise Exception(
            f"encountered range() call with unknown parameters: range({vargs})"
        )

    def visit_print(self, node, vargs: List[str]) -> str:
        self._uses_print = True
        if not vargs:
            return 'py_print("")'

        parts = []
        for n, varg in zip(node.args, vargs):
            elt = _print_list_elt_type(self, n)
            if elt is not None:
                if elt == "str":
                    self._helpers.add("py_fmt_vec_str")
                    parts.append(f"${{py_fmt_vec_str({varg})}}")
                else:
                    self._helpers.add("py_fmt_vec")
                    parts.append(f"${{py_fmt_vec({varg})}}")
            elif isinstance(n, ast.Constant) and isinstance(n.value, str):
                parts.append(_escape_blood_interp_str(n.value))
            elif (
                isinstance(n, ast.Constant)
                and isinstance(n.value, (int, float))
                and not isinstance(n.value, bool)
            ):
                parts.append(str(n.value))
            elif (
                isinstance(n, ast.JoinedStr)
                and varg.startswith('"')
                and varg.endswith('"')
            ):
                parts.append(varg[1:-1])
            else:
                parts.append(f"${{{varg}}}")

        joined = " ".join(parts)
        return f'py_print("{joined}")'

    def visit_exit(self, node, vargs: List[str]) -> str:
        code = vargs[0] if vargs else "0"
        if self._in_main:
            self._main_returns_u8 = True
            return f"return {blood_cast(code, 'u8')}"
        self._uses_exit = True
        return f"std.os.exit({blood_cast(code, 'u8')})"

    def visit_min_max(self, node, vargs: List[str], is_max: bool) -> str:
        fn_name = "max" if is_max else "min"
        self._typename_from_annotation(node.args[0])
        if len(vargs) == 1:
            helper = f"py_vec_{fn_name}"
            self._helpers.add(helper)
            return f"{helper}({vargs[0]})"

        ann = getattr(node.args[0], "annotation", None)
        t0 = self._typename_from_annotation(node.args[0])
        if (ann and get_id(ann) == "float") or t0 in BLOOD_FLOAT_TYPES:
            res = vargs[0]
            for a in vargs[1:]:
                res = f"std.f64.{fn_name}({res}, {a})"
            return res

        res = vargs[0]
        for a in vargs[1:]:
            res = f"std.num.{fn_name}({res}, {a})"
        return res

    def visit_cast(self, node, vargs: List[str], cast_to: str) -> str:
        if not vargs:
            if cast_to in BLOOD_INT_TYPES:
                return f"0{cast_to}" if cast_to != "i32" else "0"
            if cast_to in BLOOD_FLOAT_TYPES:
                return "0.0"
            if cast_to == "bool":
                return "false"
            if cast_to == "str":
                return '""'
        arg_node = node.args[0]
        arg_type = self._typename_from_annotation(arg_node)
        if cast_to == "str":
            if arg_type == "str":
                return vargs[0]
            return f'"${{{vargs[0]}}}"'
        if cast_to == "bool":
            if arg_type == "bool":
                return vargs[0]
            if arg_type == "str":
                return f"!({vargs[0]}).is_empty()"
            val = vargs[0]
            if (
                isinstance(arg_node, ast.Constant)
                and isinstance(arg_node.value, int)
                and not isinstance(arg_node.value, bool)
            ):
                val = f"{val}i32"
            return f"({val} != 0)"
        if arg_type == "str" and cast_to in BLOOD_INT_TYPES:
            return f"(try {{ std.num.parse_{cast_to}({vargs[0]})? }} catch {{ _ => 0{cast_to} }})"
        if arg_type == "str" and cast_to == "f64":
            return f"(try {{ std.num.parse_f64({vargs[0]})? }} catch {{ _ => 0.0 }})"
        if (
            isinstance(arg_node, ast.Constant)
            and isinstance(arg_node.value, (int, float))
            and not isinstance(arg_node.value, bool)
        ):
            if cast_to in BLOOD_INT_TYPES and isinstance(arg_node.value, int):
                return f"{vargs[0]}{cast_to}"
            if cast_to in BLOOD_FLOAT_TYPES:
                val = vargs[0]
                return val if "." in val else f"{val}.0"
        return blood_cast(vargs[0], cast_to, arg_type)

    def visit_check(self, node, vargs: List[str]) -> str:
        return f"assert {vargs[0]}"

    def visit_prove(self, node, vargs: List[str]) -> str:
        fn_name = vargs[0]
        arity = 1
        if node.args and hasattr(node, "scopes") and node.scopes:
            fndef = node.scopes.find(get_id(node.args[0]))
            if isinstance(fndef, ast.FunctionDef):
                arity = len(fndef.args.args)
        vars_list = [f"__b{i}" for i in range(arity)]
        code = f"assert {fn_name}({', '.join(vars_list)})"
        for v in reversed(vars_list):
            indented = "\n".join(f"    {line}" for line in code.splitlines())
            code = f"for {v} in [false, true] {{\n{indented}\n}}"
        return code

    def visit_floor(self, node, vargs: List[str]) -> str:
        arg_type = self._typename_from_annotation(node.args[0])
        val = (
            vargs[0]
            if arg_type in BLOOD_FLOAT_TYPES
            else blood_cast(vargs[0], "f64", arg_type)
        )
        return f"std.f64.floor({val}).to_i32()"

    def visit_sum(self, node, vargs: List[str]) -> str:
        self._helpers.add("py_sum_i32")
        return f"py_sum_i32({vargs[0]})"

    def visit_reversed(self, node, vargs: List[str]) -> str:
        self._helpers.add("py_reversed")
        return f"py_reversed({vargs[0]})"


FIXED_SIZE_INT_MAP = {
    fixed: functools.partial(BloodTranspilerPlugins.visit_cast, cast_to=fixed)
    for fixed in ("i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64")
}

SMALL_DISPATCH_MAP = {
    "len": lambda n, vargs: f"({vargs[0]}).len().to_i32()",
    "abs": lambda n, vargs: f"({vargs[0]}).abs()",
    "list": lambda n, vargs: f"{vargs[0]}",
}

SMALL_USINGS_MAP: Dict[str, str] = {}

DISPATCH_MAP = {
    "max": functools.partial(BloodTranspilerPlugins.visit_min_max, is_max=True),
    "min": functools.partial(BloodTranspilerPlugins.visit_min_max, is_max=False),
    "floor": BloodTranspilerPlugins.visit_floor,
    "range": BloodTranspilerPlugins.visit_range,
    "xrange": BloodTranspilerPlugins.visit_range,
    "print": BloodTranspilerPlugins.visit_print,
    "int": functools.partial(BloodTranspilerPlugins.visit_cast, cast_to="i32"),
    "float": functools.partial(BloodTranspilerPlugins.visit_cast, cast_to="f64"),
    "bool": functools.partial(BloodTranspilerPlugins.visit_cast, cast_to="bool"),
    "str": functools.partial(BloodTranspilerPlugins.visit_cast, cast_to="str"),
    "sum": BloodTranspilerPlugins.visit_sum,
    "reversed": BloodTranspilerPlugins.visit_reversed,
    "check": BloodTranspilerPlugins.visit_check,
    "prove": BloodTranspilerPlugins.visit_prove,
    **FIXED_SIZE_INT_MAP,
}

MODULE_DISPATCH_TABLE: Dict[str, str] = {}

CLASS_DISPATCH_TABLE: Dict[object, Callable] = {}

ATTR_DISPATCH_TABLE: Dict[str, Callable] = {}

FuncType = Union[Callable, str]

FUNC_DISPATCH_TABLE: Dict[FuncType, Tuple[Callable, bool]] = {
    math.pow: (
        lambda self, node, vargs: f"std.f64.pow({blood_cast(vargs[0], 'f64')}, {blood_cast(vargs[1], 'f64')})",
        False,
    ),
    math.floor: (
        lambda self, node, vargs: f"std.f64.floor({blood_cast(vargs[0], 'f64')}).to_i32()",
        False,
    ),
    math.ceil: (
        lambda self, node, vargs: f"std.f64.ceil({blood_cast(vargs[0], 'f64')}).to_i32()",
        False,
    ),
    math.sqrt: (
        lambda self, node, vargs: f"std.f64.sqrt({blood_cast(vargs[0], 'f64')})",
        False,
    ),
    math.sin: (
        lambda self, node, vargs: f"std.f64.sin({blood_cast(vargs[0], 'f64')})",
        False,
    ),
    math.cos: (
        lambda self, node, vargs: f"std.f64.cos({blood_cast(vargs[0], 'f64')})",
        False,
    ),
    math.tan: (
        lambda self, node, vargs: f"std.f64.tan({blood_cast(vargs[0], 'f64')})",
        False,
    ),
    math.asin: (
        lambda self, node, vargs: f"std.f64.asin({blood_cast(vargs[0], 'f64')})",
        False,
    ),
    math.acos: (
        lambda self, node, vargs: f"std.f64.acos({blood_cast(vargs[0], 'f64')})",
        False,
    ),
    math.atan: (
        lambda self, node, vargs: f"std.f64.atan({blood_cast(vargs[0], 'f64')})",
        False,
    ),
    os.unlink: (
        lambda self, node, vargs: f"try {{ std.sys.Fs.remove({vargs[0]})? }} catch {{ _ => () }}",
        False,
    ),
    sys.exit: (BloodTranspilerPlugins.visit_exit, False),
}

FUNC_USINGS_MAP: Dict[FuncType, str] = {}
