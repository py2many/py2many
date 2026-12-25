from pathlib import Path
from unittest.mock import Mock

import pytest
import spy_ast.ast as ast

from py2many.cli import _get_all_settings, _transpile
from py2many.exceptions import AstNotImplementedError
from py2many.rewriters import ChainedCompareRewriter

LANGS = sorted(set(_get_all_settings(Mock(indent=4))) - {"python"})


def rewrite(source, language="cpp"):
    return ast.unparse(ChainedCompareRewriter(language).visit(ast.parse(source)))


@pytest.mark.parametrize(
    "source,expected",
    [
        ("a < b", "a < b"),
        ("a < b < c", "a < b and b < c"),
        ("a < b <= c != d", "a < b and b <= c and (c != d)"),
        ("0 < len(x) < 9", "0 < len(x) and len(x) < 9"),
        ("f() < b < g()", "f() < b and b < g()"),
        ("(a < b < c) == d", "(a < b and b < c) == d"),
    ],
)
def test_expand(source, expected):
    assert rewrite(source) == ast.unparse(ast.parse(expected))


@pytest.mark.parametrize("source", ["a < f() < c", "a < o.f() < c", "a < (b := 1) < c"])
def test_side_effects_are_rejected(source):
    with pytest.raises(AstNotImplementedError, match="chained comparison"):
        rewrite(source)


def test_python_is_unchanged():
    assert rewrite("a < f() < c", "python") == "a < f() < c"


@pytest.mark.parametrize("lang", LANGS)
def test_all_backends(lang):
    source = """
def f(a: int, b: int, c: int, d: bool) -> bool:
    return (a < b < c) == d
"""
    settings = _get_all_settings(Mock(indent=4, extension=False))[lang]
    output = _transpile([Path("test.py")], [source], settings)[0][0]
    if lang == "smt":
        assert "(= (and (< a b) (< b c)) d)" in output
    else:
        output = output.replace(" and ", "&&").replace(" && ", "&&")
        assert "(a < b&&b < c) == d" in output
