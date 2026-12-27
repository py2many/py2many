"""Tests for the spy-dialect path: cases that are not valid
CPython but parse with spy-ast (e.g. match expressions).

Full programs using match expressions live in ``tests/spy-cases/`` and are
exercised through the shared ``test_cli.py`` matrix (which runs their
``tests/expected/{case}.py`` python backend output for golden output). The tests here cover
what the matrix cannot: single-evaluation of hoisted subjects and the
missing-wildcard error.
"""

import ast
import shutil
import subprocess
import sys
from pathlib import Path

import pytest
import spy_ast

from py2many.cli import main

TESTS_DIR = Path(__file__).parent
LEAN_RUNNER = TESTS_DIR.parent / "scripts" / "lean-runner.sh"


def test_python_match_subject_evaluated_once(tmp_path):
    source = tmp_path / "once.py"
    source.write_text(
        "def f(x: int) -> int:\n"
        "    print(1)\n"
        "    return x\n"
        "def describe(x: int) -> int:\n"
        "    return match f(x):\n"
        "        1: 10\n"
        "        _: 20\n"
        'if __name__ == "__main__":\n'
        "    print(describe(2))\n"
    )
    outdir = tmp_path / "py"
    rv = main(args=["--python", str(source), "--outdir", str(outdir)])
    assert rv == 0
    proc = subprocess.run(
        [sys.executable, str(outdir / "once.py")],
        capture_output=True,
        text=True,
    )
    assert proc.returncode == 0, proc.stderr
    # f(x) evaluated exactly once despite appearing in every test
    assert proc.stdout == "1\n20\n"


def test_python_match_missing_wildcard_fails(tmp_path):
    source = tmp_path / "nowrap.py"
    source.write_text(
        "def describe(x: int) -> int:\n"
        "    return match x:\n"
        "        1: 10\n"
        'if __name__ == "__main__":\n'
        "    print(describe(1))\n"
    )
    outdir = tmp_path / "py"
    rv = main(args=["--python", str(source), "--outdir", str(outdir)])
    assert rv != 0


@pytest.mark.parametrize(
    "case", sorted((TESTS_DIR / "cases").glob("*.py")), ids=lambda p: p.stem
)
def test_cases_are_cpython(case):
    # Dialect sources belong in tests/spy-cases, not tests/cases.
    ast.parse(case.read_text(), filename=str(case))


@pytest.mark.parametrize(
    "case", sorted((TESTS_DIR / "spy-cases").glob("*.py")), ids=lambda p: p.stem
)
def test_spy_cases_are_dialect(case):
    source = case.read_text()
    # Valid CPython belongs in tests/cases, not tests/spy-cases.
    with pytest.raises(SyntaxError):
        ast.parse(source, filename=str(case))
    spy_ast.parse(source)


def test_rust_annotated_dependent_type_alias(tmp_path):
    source = tmp_path / "dep_alias.py"
    source.write_text(
        "from typing import Annotated\n"
        "from py2many.spec import DependentType\n"
        "Uid = Annotated[int, lambda uid: 0 < uid < 1000]\n"
        "SmallUid = DependentType(int, lambda x: 0 < x < 100)\n"
        "def get_uid(u: Uid) -> int:\n"
        "    return u\n"
        "def get_small(s: SmallUid) -> int:\n"
        "    return s\n"
    )
    outdir = tmp_path / "rs"
    rv = main(args=["--rust", str(source), "--outdir", str(outdir)])
    assert rv == 0
    rs = (outdir / "dep_alias.rs").read_text()
    assert "pub type Uid = i32;" in rs
    assert "pub type SmallUid = i32;" in rs
    assert "Annotated[" not in rs
    assert "DependentType(" not in rs


def test_rust_chained_compare(tmp_path):
    source = tmp_path / "chained.py"
    source.write_text(
        "from ctypes import c_int64\n"
        "def in_printable(c: c_int64) -> bool:\n"
        "    return 32 <= c <= 126\n"
        "def classify(c: c_int64) -> int:\n"
        "    return match c:\n"
        "        10: 1\n"
        "        _: 2 if 32 <= c <= 126 else 3\n"
    )
    outdir = tmp_path / "rs"
    rv = main(args=["--rust", str(source), "--outdir", str(outdir)])
    assert rv == 0
    rs = (outdir / "chained.rs").read_text()
    assert rs.count("126") == 2
    assert "&&" in rs


def test_lean_nested_match_expression(tmp_path):
    source = tmp_path / "nested_match.py"
    source.write_text(
        "from typing import Annotated\n"
        "from py2many.theorem import by, lemma\n"
        "Month = Annotated[int, lambda m: 1 <= m <= 12]\n"
        "def days_in_month(m: Month, leap: int) -> int:\n"
        "    return match m:\n"
        "        2: match leap:\n"
        "            1: 29\n"
        "            _: 28\n"
        "        4: 30\n"
        "        _: 31\n"
        "@lemma\n"
        '@by("native_decide")\n'
        "def check_days() -> bool:\n"
        "    return days_in_month(2, 1) == 29 and days_in_month(4, 0) == 30\n"
    )
    outdir = tmp_path / "lean"
    rv = main(args=["--lean", str(source), "--outdir", str(outdir)])
    assert rv == 0
    lean_file = outdir / "nested_match.lean"
    lean_src = lean_file.read_text()
    assert "match m.val with" in lean_src
    assert "match leap with" in lean_src
    if shutil.which("lake") and LEAN_RUNNER.exists():
        proc = subprocess.run(
            [str(LEAN_RUNNER), "build", str(lean_file)],
            capture_output=True,
            text=True,
        )
        assert proc.returncode == 0, proc.stderr


def test_list_extend_marks_mutable(tmp_path):
    source = tmp_path / "extend_mut.py"
    source.write_text(
        "from typing import List\n"
        "from py2many.theorem import by, lemma\n"
        "def concat(xs: List[int], ys: List[int]) -> List[int]:\n"
        "    out: List[int] = []\n"
        "    out.extend(xs)\n"
        "    out.extend(ys)\n"
        "    return out\n"
        "@lemma\n"
        '@by("native_decide")\n'
        "def check_concat() -> bool:\n"
        "    return concat([1, 2], [3]) == [1, 2, 3]\n"
    )
    rs_out = tmp_path / "rs"
    assert main(args=["--rust", str(source), "--outdir", str(rs_out)]) == 0
    rs = (rs_out / "extend_mut.rs").read_text()
    assert "let mut out" in rs
    assert "out.extend(" in rs

    lean_out = tmp_path / "lean"
    assert main(args=["--lean", str(source), "--outdir", str(lean_out)]) == 0
    lean_file = lean_out / "extend_mut.lean"
    lean_src = lean_file.read_text()
    assert "let mut out" in lean_src
    if shutil.which("lake") and LEAN_RUNNER.exists():
        proc = subprocess.run(
            [str(LEAN_RUNNER), "build", str(lean_file)],
            capture_output=True,
            text=True,
        )
        assert proc.returncode == 0, proc.stderr
