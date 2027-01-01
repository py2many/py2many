import ast
import re

from py2many.analysis import get_id
from py2many.clike import CLikeTranspiler as CommonCLikeTranspiler

from .inference import (
    BLOOD_CONTAINER_TYPE_MAP,
    BLOOD_RANK_TO_TYPE,
    BLOOD_TYPE_MAP,
    BLOOD_WIDTH_RANK,
)

# Mapped Blood types that are Copy.
BLOOD_COPY_TYPES = frozenset(
    [
        "i8",
        "i16",
        "i32",
        "i64",
        "u8",
        "u16",
        "u32",
        "u64",
        "f32",
        "f64",
        "bool",
    ]
)

BLOOD_INT_TYPES = frozenset(
    [
        "i8",
        "i16",
        "i32",
        "i64",
        "u8",
        "u16",
        "u32",
        "u64",
    ]
)

BLOOD_FLOAT_TYPES = frozenset(["f32", "f64"])

BLOOD_NUMERIC_TYPES = BLOOD_INT_TYPES | BLOOD_FLOAT_TYPES

# Allowed as names in Python but treated as keywords in Blood.
BLOOD_KEYWORDS = frozenset(
    [
        "struct",
        "type",
        "match",
        "impl",
        "const",
        "enum",
        "extern",
        "fn",
        "loop",
        "move",
        "mut",
        "pub",
        "priv",
        "ref",
        "trait",
        "where",
        "use",
        "unsafe",
        "self",
        "region",
        "recur",
        "test",
        "layer",
        "service",
        "provide",
        "needs",
        "fails",
        "fail",
        "requires",
        "ensures",
        "defer",
        "errdefer",
        "linear",
        "view",
        "let",
        "in",
        "is",
        "try",
        "catch",
        "break",
        "continue",
        "return",
        "for",
        "while",
        "if",
        "else",
        "assert",
    ]
)


def blood_cast(expr: str, target_type: str, source_type: str | None = None) -> str:
    """Emit a Blood numeric/bool conversion (Blood has no `as` operator)."""
    if not target_type or target_type == "_" or target_type == source_type:
        return expr
    stripped = expr.strip()
    if re.fullmatch(r"-?\d+", stripped):
        if target_type in BLOOD_INT_TYPES:
            return f"{stripped}{target_type}"
        if target_type == "f64":
            return f"{stripped}.0"
        if target_type == "f32":
            return f"{stripped}.0f32"
    if source_type == "bool" and target_type in BLOOD_INT_TYPES:
        return f"(if {expr} {{ 1{target_type} }} else {{ 0{target_type} }})"
    if source_type == "bool" and target_type in BLOOD_FLOAT_TYPES:
        return f"(if {expr} {{ 1.0{target_type} }} else {{ 0.0{target_type} }})"
    if target_type in BLOOD_NUMERIC_TYPES:
        # Avoid chaining redundant casts like (x).to_i32().to_i32()
        suffix = f".to_{target_type}()"
        if expr.endswith(suffix):
            return expr
        return f"({expr}){suffix}"
    return expr


class CLikeTranspiler(CommonCLikeTranspiler):
    def __init__(self):
        super().__init__()
        CommonCLikeTranspiler._type_map = BLOOD_TYPE_MAP
        CommonCLikeTranspiler._container_type_map = BLOOD_CONTAINER_TYPE_MAP
        self._keywords = BLOOD_KEYWORDS

    def comment(self, text: str) -> str:
        lines = text.splitlines()
        if not lines:
            return "//"
        return "\n".join(f"// {line}" if line else "//" for line in lines)

    def _cast(self, name: str, to: str) -> str:
        return blood_cast(name, to)

    @classmethod
    def _combine_value_index(cls, value_type, index_type) -> str:
        if (
            value_type == "Callable"
            and isinstance(index_type, list)
            and len(index_type) == 2
        ):
            arg_types, ret_type = index_type
            if isinstance(arg_types, list):
                args_str = ", ".join(arg_types)
            else:
                args_str = str(arg_types)
            return f"fn({args_str}) -> {ret_type}"
        return super()._combine_value_index(value_type, index_type)

    @classmethod
    def _typename_from_type_node(cls, node):
        if isinstance(node, ast.Subscript) and get_id(node.value) == "Callable":
            if isinstance(node.slice, ast.Tuple) and len(node.slice.elts) == 2:
                params_node, ret_node = node.slice.elts
                if isinstance(params_node, ast.List):
                    param_types = [
                        cls._typename_from_type_node(p) for p in params_node.elts
                    ]
                else:
                    param_types = [cls._typename_from_type_node(params_node)]
                ret_type = cls._typename_from_type_node(ret_node)
                return f"fn({', '.join(param_types)}) -> {ret_type}"
        if isinstance(node, ast.Subscript) and get_id(node.value) == "Result":
            elts = (
                node.slice.elts if isinstance(node.slice, ast.Tuple) else [node.slice]
            )
            if len(elts) == 2:
                arg0 = cls._typename_from_type_node(elts[0])
                arg1 = cls._typename_from_type_node(elts[1])
                node.container_type = ("Result", [arg0, arg1])
                return f"Result<{arg0}, {arg1}>"
        return super()._typename_from_type_node(node)

    def visit_Name(self, node) -> str:
        if node.id == "self":
            return "this"
        if node.id in self._keywords:
            return node.id + "_"
        return super().visit_Name(node)

    def visit_BinOp(self, node) -> str:
        if isinstance(node.op, ast.Pow):
            left = self.visit(node.left)
            right = self.visit(node.right)
            op_type = self._typename_from_annotation(node)
            expr = f"std.f64.pow({blood_cast(left, 'f64')}, {blood_cast(right, 'f64')})"
            if op_type in BLOOD_INT_TYPES:
                return blood_cast(expr, op_type, "f64")
            return expr

        left = self.visit(node.left)
        op = self.visit(node.op)
        right = self.visit(node.right)

        left_type = self._typename_from_annotation(node.left)
        right_type = self._typename_from_annotation(node.right)
        op_type = self._typename_from_annotation(node)

        # Blood does not allow &, |, ^ on bool; lower to logical equivalents.
        if left_type == "bool" and right_type == "bool":
            if isinstance(node.op, ast.BitAnd):
                return f"({left} && {right})"
            if isinstance(node.op, ast.BitOr):
                return f"({left} || {right})"
            if isinstance(node.op, ast.BitXor):
                return f"({left} != {right})"

        # Python string concatenation with `+` -> std.text.concat
        if isinstance(node.op, ast.Add) and (left_type == "str" or right_type == "str"):
            return f"std.text.concat({left}, {right})"

        # Python true division `/` produces f64 when operands are floats or result is f64
        if isinstance(node.op, ast.Div):
            if (
                left_type in BLOOD_FLOAT_TYPES
                or right_type in BLOOD_FLOAT_TYPES
                or op_type in BLOOD_FLOAT_TYPES
            ):
                if left_type not in BLOOD_FLOAT_TYPES:
                    left = blood_cast(left, "f64", left_type)
                if right_type not in BLOOD_FLOAT_TYPES:
                    right = blood_cast(right, "f64", right_type)
                return f"({left} / {right})"

        # Shift operators in Blood: right operand must match or be unsigned/compatible
        if isinstance(node.op, (ast.LShift, ast.RShift)):
            if left_type in BLOOD_INT_TYPES and right_type in BLOOD_INT_TYPES:
                if left_type != right_type:
                    right = blood_cast(right, left_type, right_type)
            return f"({left} {op} {right})"

        left_rank = BLOOD_WIDTH_RANK.get(left_type, -1)
        right_rank = BLOOD_WIDTH_RANK.get(right_type, -1)
        left_target_rank = left_rank
        right_target_rank = right_rank

        if op_type != self._default_type and op_type in BLOOD_WIDTH_RANK:
            op_rank = BLOOD_WIDTH_RANK[op_type]
            left_target_rank = max(left_rank, op_rank)
            right_target_rank = max(right_rank, op_rank)
            # Keep both sides at the same target rank
            common_rank = max(left_target_rank, right_target_rank)
            left_target_rank = right_target_rank = common_rank
        elif left_rank >= 0 and right_rank >= 0 and left_rank != right_rank:
            common_rank = max(left_rank, right_rank)
            left_target_rank = right_target_rank = common_rank

        if right_target_rank > right_rank and right_rank >= 0:
            right_target_type = BLOOD_RANK_TO_TYPE[right_target_rank]
            right = blood_cast(right, right_target_type, right_type)
        if left_target_rank > left_rank and left_rank >= 0:
            left_target_type = BLOOD_RANK_TO_TYPE[left_target_rank]
            left = blood_cast(left, left_target_type, left_type)

        if isinstance(node.op, (ast.Mult, ast.Div, ast.FloorDiv)):
            return f"({left} {op} {right})"
        return f"({left} {op} {right})"

    def visit_BoolOp(self, node) -> str:
        op = self.visit(node.op)
        ret = f" {op} ".join(self.visit(v) for v in node.values)
        # ChainedCompareRewriter marks rewritten chains with `parenthesize`;
        # CLikeTranspiler.visit() adds that outer pair. Avoid doubling it.
        return ret if getattr(node, "parenthesize", False) else f"({ret})"

    def _visit_compare_pair(self, left_node, op_node, right_node) -> str:
        left_type = self._typename_from_annotation(left_node)
        right_type = self._typename_from_annotation(right_node)

        left = self.visit(left_node)
        op = self.visit(op_node)
        right = self.visit(right_node)

        # Blood rejects untyped integer literals compared to each other (e.g. `0 == 1`).
        if (
            isinstance(left_node, ast.Constant)
            and isinstance(left_node.value, int)
            and not isinstance(left_node.value, bool)
            and isinstance(right_node, ast.Constant)
            and isinstance(right_node.value, int)
            and not isinstance(right_node.value, bool)
        ):
            left = f"{left}i32"
            right = f"{right}i32"
            return f"{left} {op} {right}"

        left_rank = BLOOD_WIDTH_RANK.get(left_type, -1)
        right_rank = BLOOD_WIDTH_RANK.get(right_type, -1)

        if left_rank > right_rank and right_rank >= 0:
            right = blood_cast(right, left_type, right_type)
        elif right_rank > left_rank and left_rank >= 0:
            left = blood_cast(left, right_type, left_type)

        return f"{left} {op} {right}"

    def visit_Compare(self, node) -> str:
        if len(node.ops) == 1:
            return self._visit_compare_pair(node.left, node.ops[0], node.comparators[0])
        parts = []
        lhs = node.left
        for op_node, rhs in zip(node.ops, node.comparators):
            parts.append(self._visit_compare_pair(lhs, op_node, rhs))
            lhs = rhs
        return " && ".join(parts)
