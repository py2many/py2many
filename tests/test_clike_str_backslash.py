import ast

from py2many.clike import CLikeTranspiler


def test_visit_str_escapes_backslash():
    t = CLikeTranspiler()
    # Python value: C:\path (one backslash)
    node = ast.Constant(value="C:\\path")
    result = t.visit_Str(node)
    # The generated literal must double the backslash so the target
    # language reads the same string value as Python.
    assert result == '"C:\\\\path"', f"unexpected literal: {result!r}"


def test_visit_str_escapes_backslash_n():
    t = CLikeTranspiler()
    # Python value: backslash + n (two characters)
    node = ast.Constant(value="\\n")
    result = t.visit_Str(node)
    # Must be emitted as \\n (three chars inside quotes) not \n (newline escape)
    assert result == '"\\\\n"', f"unexpected literal: {result!r}"


def test_visit_str_still_escapes_quote():
    t = CLikeTranspiler()
    node = ast.Constant(value='say "hi"')
    result = t.visit_Str(node)
    assert result == '"say \\"hi\\""', f"unexpected literal: {result!r}"
