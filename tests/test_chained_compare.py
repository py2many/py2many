import re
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


@pytest.mark.parametrize(
    "source",
    [
        "def len(x):\n    return next(x)\n\ny = 0 < len(x) < 9",
        "def f(a, b, c):\n    len = lambda x: 1\n    return a < len(b) < c",
        "def f(a, b, c, len):\n    return a < len(b) < c",
        "from foo import len\n\ndef f(a, b, c):\n    return a < len(b) < c",
    ],
)
def test_redefined_builtin_is_rejected(source):
    settings = _get_all_settings(Mock(indent=4, extension=False))["cpp"]
    with pytest.raises(AstNotImplementedError, match="chained comparison"):
        _transpile(
            [Path("test.py")],
            [source],
            settings,
            _suppress_exceptions=None,
        )


def test_operands_are_not_shared():
    tree = ChainedCompareRewriter("cpp").visit(ast.parse("a < b[0] < c"))
    first, second = tree.body[0].value.values
    assert first.comparators[0] is not second.left


@pytest.mark.parametrize("lang", LANGS)
@pytest.mark.parametrize(
    "source,expected,smt",
    [
        ("a < b < c", "a < b and b < c", "(and (< a b) (< b c))"),
        (
            "a < (b or c) < d",
            "a < (b or c) and (b or c) < d",
            "(and (< a (or b c)) (< (or b c) d))",
        ),
        (
            "a < (b == c) < d",
            "a < (b == c) and (b == c) < d",
            "(and (< a (= b c)) (< (= b c) d))",
        ),
        (
            "(a < b < c) == d",
            "(a < b and b < c) == d",
            "(= (and (< a b) (< b c)) d)",
        ),
    ],
)
def test_precedence(lang, source, expected, smt):
    code = f"def f(a: bool, b: bool, c: bool, d: bool) -> bool:\n    return {source}\n"
    settings = _get_all_settings(Mock(indent=4, extension=False))[lang]
    output = _transpile([Path("test.py")], [code], settings)[0][0]
    if lang == "smt":
        assert smt in output
        return
    # The operators have the same relative precedence as in Python. Parse the
    # generated expression to check that no parentheses are missing.
    generated = re.search(r"(?:return|Bool :=) (.*?)[;}]*$", output, re.MULTILINE)[1]
    generated = generated.replace("&&", " and ").replace("||", " or ")
    assert ast.dump(ast.parse(generated)) == ast.dump(ast.parse(expected))
