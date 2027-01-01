import ast

from py2many.clike import CLikeTranspiler, c_symbol


def test_c_symbol():
    source = ast.parse("x == y")
    equals_symbol = source.body[0].value.ops[0]
    assert c_symbol(equals_symbol) == "=="


def test_visit_str_escapes_backslashes_and_special_chars():
    transpiler = CLikeTranspiler()
    assert transpiler.visit_Str(ast.Constant(value=r"C:\path")) == r'"C:\\path"'
    assert transpiler.visit_Str(ast.Constant(value=r"C:\new\tab")) == r'"C:\\new\\tab"'
    assert transpiler.visit_Str(ast.Constant(value='a"b\nc\rd\te\\f')) == r'"a\"b\nc\rd\te\\f"'
