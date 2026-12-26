import ast

from py2many.analysis import get_id
from py2many.clike import CLikeTranspiler as CommonCLikeTranspiler
from py2many.clike import LifeTime

from .inference import (
    RUST_CONTAINER_TYPE_MAP,
    RUST_RANK_TO_TYPE,
    RUST_TYPE_MAP,
    RUST_WIDTH_RANK,
    is_rust_reference,
)
from .rust_ast import RustNode

# Mapped Rust types that are Copy (sealed payload accessors return
# these by value, everything else by borrow).
RUST_COPY_TYPES = frozenset(
    [
        "i8",
        "i16",
        "i32",
        "i64",
        "u8",
        "u16",
        "u32",
        "u64",
        "usize",
        "isize",
        "f32",
        "f64",
        "bool",
        "char",
    ]
)

# allowed as names in Python but treated as keywords in Rust
RUST_KEYWORDS = frozenset(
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
        "ref",
        "trait",
        "where",
        "use",
        "unsafe",
    ]
)


class CLikeTranspiler(CommonCLikeTranspiler):
    def __init__(self):
        super().__init__()
        CommonCLikeTranspiler._type_map = RUST_TYPE_MAP
        CommonCLikeTranspiler._container_type_map = RUST_CONTAINER_TYPE_MAP
        self._keywords = RUST_KEYWORDS

    @classmethod
    def _map_type(cls, typename, lifetime=LifeTime.UNKNOWN) -> str:
        ret = CommonCLikeTranspiler._map_type(typename, lifetime)
        if lifetime == LifeTime.STATIC and ret[0] == "&":
            return f"&'static {ret[1:]}"
        return ret

    @classmethod
    def _combine_value_index(cls, value_type, index_type) -> str:
        if value_type == "Result" and isinstance(index_type, list):
            # anyhow::Result<T>: the error type is fixed by the backend
            return f"Result<{index_type[0]}>"
        return super()._combine_value_index(value_type, index_type)

    @classmethod
    def _typename_from_type_node(cls, node):
        if isinstance(node, ast.Subscript) and get_id(node.value) == "Result":
            elts = (
                node.slice.elts if isinstance(node.slice, ast.Tuple) else [node.slice]
            )
            if len(elts) == 2:
                # anyhow::Result<T>: the error type is fixed by the backend
                arg0 = cls._typename_from_type_node(elts[0])
                node.container_type = ("Result", [arg0])
                return f"Result<{arg0}>"
        return super()._typename_from_type_node(node)

    def visit_Name(self, node) -> RustNode:
        if node.id in self._keywords:
            return node.id + "_"
        return super().visit_Name(node)

    def visit_BinOp(self, node) -> RustNode:
        if isinstance(node.op, ast.Pow):
            return f"pow({self.visit(node.left)}, {self.visit(node.right)})"

        left = self.visit(node.left)
        op = self.visit(node.op)
        right = self.visit(node.right)

        left_type = self._typename_from_annotation(node.left)
        right_type = self._typename_from_annotation(node.right)
        op_type = self._typename_from_annotation(node)

        left_rank = RUST_WIDTH_RANK.get(left_type, -1)
        right_rank = RUST_WIDTH_RANK.get(right_type, -1)
        left_target_rank = left_rank
        right_target_rank = right_rank

        op_rank = -1
        if op_type != self._default_type:
            op_rank = RUST_WIDTH_RANK.get(op_type, -1)
            left_target_rank = right_target_rank = op_rank

        if right_target_rank > right_rank:
            right_target_type = RUST_RANK_TO_TYPE[right_target_rank]
            right = f"({right} as {right_target_type})"
        if left_target_rank > left_rank:
            left_target_type = RUST_RANK_TO_TYPE[left_target_rank]
            left = f"({left} as {left_target_type})"

        # Multiplication and division binds tighter (has higher precedence) than addition and subtraction.
        # To visually communicate this we omit spaces when multiplying and dividing.
        if isinstance(node.op, (ast.Mult, ast.Div)):
            return f"({left}{op}{right})"
        else:
            return f"({left} {op} {right})"

    def _visit_compare_pair(self, left_node, op_node, right_node) -> str:
        left_type = self._typename_from_annotation(left_node)
        right_type = self._typename_from_annotation(right_node)

        left = self.visit(left_node)
        op = self.visit(op_node)
        right = self.visit(right_node)

        if not is_rust_reference(left_node) and is_rust_reference(right_node):
            right = f"*{right}"

        if is_rust_reference(left_node) and not is_rust_reference(right_node):
            left = f"*{left}"

        left_rank = RUST_WIDTH_RANK.get(left_type, -1)
        right_rank = RUST_WIDTH_RANK.get(right_type, -1)

        if left_rank > right_rank:
            right = f"({right} as {left_type})"
        elif right_rank > left_rank:
            left = f"({left} as {right_type})"

        return f"{left} {op} {right}"

    def visit_Compare(self, node) -> RustNode:
        if isinstance(node.ops[0], ast.In):
            return self.visit_In(node)
        if len(node.ops) == 1:
            return self._visit_compare_pair(node.left, node.ops[0], node.comparators[0])
        parts = []
        lhs = node.left
        for op_node, rhs in zip(node.ops, node.comparators):
            parts.append(self._visit_compare_pair(lhs, op_node, rhs))
            lhs = rhs
        return " && ".join(parts)

    def visit_In(self, node) -> RustNode:
        left = self.visit(node.left)
        right = self.visit(node.comparators[0])
        return f"{right}.any({left})"
