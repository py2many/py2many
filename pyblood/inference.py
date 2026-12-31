import ast
from ctypes import (
    c_int8,
    c_int16,
    c_int32,
    c_int64,
    c_uint8,
    c_uint16,
    c_uint32,
    c_uint64,
)

from py2many.analysis import get_id
from py2many.inference import InferTypesTransformer, LanguageInferenceBase

BLOOD_TYPE_MAP = {
    int: "i32",
    float: "f64",
    bytes: "Vec<u8>",
    str: "str",
    bool: "bool",
    c_int8: "i8",
    c_int16: "i16",
    c_int32: "i32",
    c_int64: "i64",
    c_uint8: "u8",
    c_uint16: "u16",
    c_uint32: "u32",
    c_uint64: "u64",
}

BLOOD_CONTAINER_TYPE_MAP = {
    "List": "Vec",
    "Dict": "Map",
    "Set": "Set",
    "Optional": "Option",
    "Result": "Result",
}

BLOOD_WIDTH_RANK = {
    "bool": 0,
    "i8": 1,
    "u8": 2,
    "i16": 3,
    "u16": 4,
    "i32": 5,
    "u32": 6,
    "i64": 7,
    "u64": 8,
    "f32": 9,
    "f64": 10,
}

BLOOD_RANK_TO_TYPE = {v: k for k, v in BLOOD_WIDTH_RANK.items()}


class BloodInference(LanguageInferenceBase):
    TYPE_MAP = BLOOD_TYPE_MAP
    CONTAINER_TYPE_MAP = BLOOD_CONTAINER_TYPE_MAP
    WIDTH_RANK = BLOOD_WIDTH_RANK


def map_type(typename):
    return BloodInference.map_type(typename)


def get_inferred_blood_type(node):
    return BloodInference.get_inferred_language_type(node, "blood_annotation")


class InferBloodTypesTransformer(InferTypesTransformer):
    """Implements Blood type inference logic as opposed to Python type inference logic."""

    def visit_Call(self, node):
        super().visit_Call(node)
        if isinstance(node.func, ast.Attribute) and node.func.attr in (
            "split",
            "rsplit",
            "splitlines",
        ):
            ann = ast.Subscript(value=ast.Name(id="List"), slice=ast.Name(id="str"))
            ast.fix_missing_locations(ann)
            node.annotation = ann
        return node

    def visit_BinOp(self, node):
        self.generic_visit(node)

        if isinstance(node.left, ast.Name):
            lvar = node.scopes.find(get_id(node.left))
        else:
            lvar = node.left

        if isinstance(node.right, ast.Name):
            rvar = node.scopes.find(get_id(node.right))
        else:
            rvar = node.right

        left = lvar.annotation if lvar and hasattr(lvar, "annotation") else None
        right = rvar.annotation if rvar and hasattr(rvar, "annotation") else None

        if left is None and right is not None:
            node.blood_annotation = get_inferred_blood_type(right)
            return node

        if right is None and left is not None:
            node.blood_annotation = get_inferred_blood_type(left)
            return node

        if right is None and left is None:
            return node

        left_id = get_id(left)
        right_id = get_id(right)

        ret = BloodInference.handle_overflow(node.op, left_id, right_id)
        node.blood_annotation = ret
        return node

    def visit_FunctionDef(self, node):
        node.no_return = True
        self.generic_visit(node)
        return node

    def visit_Return(self, node):
        self.generic_visit(node)
        fndef = None
        for scope in node.scopes:
            if isinstance(scope, ast.FunctionDef):
                fndef = scope
                break
        if fndef:
            fndef.no_return = False
        return node


def infer_blood_types(node):
    visitor = InferBloodTypesTransformer()
    visitor.visit(node)
