import ast

from py2many.analysis import is_global
from py2many.clike import CLikeTranspiler as CommonCLikeTranspiler

from .inference import SMT_TYPE_MAP, SMT_WIDTH_RANK

# allowed as names in Python but treated as keywords in Smt
smt_keywords = frozenset([])

smt_symbols = {
    ast.Eq: "=",
    ast.Is: "==",
    ast.NotEq: "!=",
    ast.Pass: "",
    ast.Mult: "*",
    ast.Add: "+",
    ast.Sub: "-",
    ast.Div: "/",
    ast.FloorDiv: "/",
    ast.Mod: "%",
    ast.Lt: "<",
    ast.Gt: ">",
    ast.GtE: ">=",
    ast.LtE: "<=",
    ast.LShift: "<<",
    ast.RShift: ">>",
    ast.BitXor: "xor",
    ast.BitOr: "or",
    ast.BitAnd: "and",
    ast.Not: "not",
    ast.IsNot: "!=",
    ast.USub: "-",
    ast.And: "and",
    ast.Or: "or",
    ast.In: "in",
}


def smt_symbol(node):
    """Find the equivalent C symbol for a Python ast symbol node"""
    symbol_type = type(node)
    return smt_symbols[symbol_type]


class CLikeTranspiler(CommonCLikeTranspiler):
    # symbolic expressions are always parenthesized
    _needs_parentheses = ()

    CONTAINER_TYPE_MAP = {
        "List": "Seq",
        "Tuple": "Array",
        "Dict": "Array",
        "Array": "Array",
        "Set": "set",
        "Optional": "Option",
        "BitVec": "BitVec",
    }

    def __init__(self):
        super().__init__()
        CommonCLikeTranspiler._type_map = SMT_TYPE_MAP
        CommonCLikeTranspiler._container_type_map = self.CONTAINER_TYPE_MAP
        self._statement_separator = ""

    @staticmethod
    def _split_union_types(typename: str):
        parts = []
        depth = 0
        start = 0
        for index, char in enumerate(typename):
            if char == "[":
                depth += 1
            elif char == "]":
                depth -= 1
            elif char == "," and depth == 0:
                parts.append(typename[start:index])
                start = index + 1
        parts.append(typename[start:])
        return parts

    @classmethod
    def _map_type(cls, typename, lifetime=None) -> str:
        if isinstance(typename, str):
            typename = typename.replace("Union [", "Union[")
        if (
            isinstance(typename, str)
            and typename.startswith("Union[")
            and typename.endswith("]")
        ):
            union_body = typename.removeprefix("Union[").removesuffix("]")
            mapped_types = {
                cls._map_type(part.strip(), lifetime)
                for part in cls._split_union_types(union_body)
            }
            if len(mapped_types) == 1:
                return mapped_types.pop()
        return super()._map_type(typename, lifetime)

    def visit(self, node):
        if type(node) in smt_symbols:
            return smt_symbol(node)
        else:
            return super().visit(node)

    def visit_Ellipsis(self, node):
        return ""

    def visit_UnaryOp(self, node):
        return f"({self.visit(node.op)} {self.visit(node.operand)})"

    def visit_BoolOp(self, node):
        op = self.visit(node.op)
        values = " ".join([self.visit(v) for v in node.values])
        return f"({op} {values})"

    def visit_Compare(self, node):
        if isinstance(node.ops[0], ast.In):
            return self.visit_In(node)

        left = self.visit(node.left)
        op = self.visit(node.ops[0])
        right = self.visit(node.comparators[0])

        return f"({op} {left} {right})"

    def _cast(self, name: str, to) -> str:
        to = to.lower()
        return f"(to_{to} {name})"

    def visit_BinOp(self, node):
        if isinstance(node.op, ast.Pow):
            left = self.visit(node.left)
            right = self.visit(node.right)
            return f"{left}^{right}"

        left = self.visit(node.left)
        op = self.visit(node.op)
        right = self.visit(node.right)

        left_type = self._typename_from_annotation(node.left)
        right_type = self._typename_from_annotation(node.right)

        left_rank = SMT_WIDTH_RANK.get(left_type, -1)
        right_rank = SMT_WIDTH_RANK.get(right_type, -1)

        if left_rank > right_rank:
            right = self._cast(right, left_type)
        elif right_rank > left_rank:
            left = self._cast(left, right_type)

        return f"({op} {left} {right})"

    def visit_Name(self, node):
        if node.id in smt_keywords:
            return node.id + "_"
        return node.id.replace("_", "-")

    def visit_In(self, node):
        left = self.visit(node.left)
        right = self.visit(node.comparators[0])
        return f"{left} in {right}"

    def visit_Expr(self, node) -> str:
        """Writing assert x > 3 is tedious"""
        ret = super().visit_Expr(node)
        if is_global(node) and isinstance(node.value, ast.Compare):
            return f"(assert {ret})"
        return ret
