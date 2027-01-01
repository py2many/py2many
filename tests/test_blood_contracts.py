"""Tests for pyblood specification and contract support.

Verifies that py2many's check/spec constructs transpile to native Blood
contracts and refinement types, and that Blood enforces them at runtime:
- ``if CHECKER.pre:`` / ``if smt_pre:`` -> ``requires <cond>``
- ``if CHECKER.post:`` -> ``ensures { r => <cond> }``
- ``if CHECKER.invariant:`` / ``if invariant:`` -> checked ``ClassName.new`` + method contracts
- ``Annotated[T, lambda ...]`` / ``DependentType(T, lambda ...)`` -> ``pub type ... = T where ...``
- ``py2many.spec.check`` / ``prove`` -> ``assert`` / exhaustive boolean checks
- ``@lemma`` / ``@theorem`` -> Blood ``test "..." { assert ... }``
"""

import shutil
import subprocess
import textwrap
from pathlib import Path

import pytest

from py2many.cli import main

ROOT_DIR = Path(__file__).parent.parent.absolute()
BLOOD_RUNNER = ROOT_DIR / "scripts" / "blood-runner.sh"
HAS_BLOOD = shutil.which("blood") is not None


def _transpile_blood(tmp_path: Path, name: str, source: str) -> Path:
    py_file = tmp_path / f"{name}.py"
    py_file.write_text(textwrap.dedent(source).lstrip())
    outdir = tmp_path / "out"
    rv = main(args=["--blood", str(py_file), "--outdir", str(outdir)])
    assert rv == 0, f"Transpilation failed for {name}"
    return outdir / f"{name}.blood"


def _run_blood(blood_file: Path) -> subprocess.CompletedProcess:
    return subprocess.run(
        [str(BLOOD_RUNNER), "run", str(blood_file)],
        capture_output=True,
        text=True,
    )


def test_requires_and_ensures_emitted(tmp_path):
    blood_file = _transpile_blood(
        tmp_path,
        "contracts_ok",
        """
        from py2many.spec import CHECKER, result

        def add_positive(a: int, b: int) -> int:
            if CHECKER.pre:
                a > 0
                b > 0
            if CHECKER.post:
                result > a
                result > b
            return a + b

        if __name__ == "__main__":
            print(add_positive(3, 4))
        """,
    )
    code = blood_file.read_text()
    assert "requires a > 0 && b > 0" in code
    assert "ensures { r => r > a && r > b }" in code

    if HAS_BLOOD:
        proc = _run_blood(blood_file)
        assert proc.returncode == 0, proc.stderr
        assert proc.stdout.strip() == "7"


@pytest.mark.skipif(not HAS_BLOOD, reason="blood compiler not installed")
def test_requires_violation_traps(tmp_path):
    blood_file = _transpile_blood(
        tmp_path,
        "req_fail",
        """
        from py2many.spec import CHECKER

        def safe_sqrt(n: int) -> int:
            if CHECKER.pre:
                n >= 0
            i: int = 0
            while i * i <= n:
                i += 1
            return i - 1

        if __name__ == "__main__":
            print(safe_sqrt(-5))
        """,
    )
    assert "requires n >= 0" in blood_file.read_text()
    proc = _run_blood(blood_file)
    assert proc.returncode != 0
    assert "requires_violation" in proc.stderr


@pytest.mark.skipif(not HAS_BLOOD, reason="blood compiler not installed")
def test_ensures_violation_traps(tmp_path):
    blood_file = _transpile_blood(
        tmp_path,
        "ens_fail",
        """
        from py2many.spec import CHECKER, result

        def buggy_inc(x: int) -> int:
            if CHECKER.post:
                result > x
            return x - 1

        if __name__ == "__main__":
            print(buggy_inc(10))
        """,
    )
    assert "ensures { r => r > x }" in blood_file.read_text()
    proc = _run_blood(blood_file)
    assert proc.returncode != 0
    assert "ensures_violation" in proc.stderr


def test_class_invariant_valid_and_violation(tmp_path):
    valid_file = _transpile_blood(
        tmp_path,
        "inv_ok",
        """
        from dataclasses import dataclass
        from py2many.spec import CHECKER, result

        @dataclass
        class BankAccount:
            balance: int

            if CHECKER.invariant:
                balance >= 0

            def deposit(self, amount: int) -> "BankAccount":
                if CHECKER.pre:
                    amount > 0
                self.balance += amount
                if CHECKER.post:
                    result.balance == self.balance + amount
                return self

        if __name__ == "__main__":
            acct = BankAccount(10)
            acct2 = acct.deposit(5)
            print(acct2.balance)
        """,
    )
    code = valid_file.read_text()
    assert "pub fn BankAccount.new(balance: i32) -> BankAccount" in code
    assert "requires balance >= 0" in code
    assert "ensures { r => r.balance >= 0 }" in code
    assert "requires this.balance >= 0 && amount > 0" in code
    assert (
        "ensures { r => r.balance >= 0 && r.balance == (this.balance + amount) }"
        in code
    )

    if HAS_BLOOD:
        proc = _run_blood(valid_file)
        assert proc.returncode == 0, proc.stderr
        assert proc.stdout.strip() == "15"

        bad_file = _transpile_blood(
            tmp_path,
            "inv_bad",
            """
            from dataclasses import dataclass
            from py2many.spec import CHECKER

            @dataclass
            class BankAccount:
                balance: int

                if CHECKER.invariant:
                    balance >= 0

            if __name__ == "__main__":
                acct = BankAccount(-1)
                print(acct.balance)
            """,
        )
        proc_bad = _run_blood(bad_file)
        assert proc_bad.returncode != 0
        assert "requires_violation" in proc_bad.stderr


def test_dependent_type_refinement_and_arrow_lambda(tmp_path):
    blood_file = _transpile_blood(
        tmp_path,
        "dep_ok",
        """
        from typing import Annotated
        from py2many.spec import DependentType

        Uid = Annotated[int, uid -> 0 < uid < 1000]
        SmallUid = DependentType(int, x -> x > 0 and x < 100)

        def get_uid(u: Uid) -> int:
            return u

        def get_small(s: SmallUid) -> int:
            return s

        if __name__ == "__main__":
            print(get_uid(42))
            print(get_small(7))
        """,
    )
    code = blood_file.read_text()
    assert "pub type Uid = i32 where (0 < self && self < 1000)" in code
    assert "pub type SmallUid = i32 where (self > 0 && self < 100)" in code

    if HAS_BLOOD:
        proc = _run_blood(blood_file)
        assert proc.returncode == 0, proc.stderr
        assert proc.stdout.splitlines() == ["42", "7"]

        bad_file = _transpile_blood(
            tmp_path,
            "dep_bad",
            """
            from typing import Annotated

            Uid = Annotated[int, lambda uid: 0 < uid < 1000]

            def get_uid(u: Uid) -> int:
                return u

            if __name__ == "__main__":
                print(get_uid(1001))
            """,
        )
        proc_bad = _run_blood(bad_file)
        assert proc_bad.returncode != 0


def test_check_prove_and_lemmas(tmp_path):
    blood_file = _transpile_blood(
        tmp_path,
        "spec_check_prove",
        """
        from py2many.spec import check, prove
        from py2many.theorem import by, lemma

        def xor_comm(a: bool, b: bool) -> bool:
            return (a != b) == (b != a)

        def double(n: int) -> int:
            return n + n

        @lemma
        @by("native_decide")
        def double_of_4() -> bool:
            return double(4) == 8

        if __name__ == "__main__":
            check(double(3) == 6)
            prove(xor_comm)
            print("OK")
        """,
    )
    code = blood_file.read_text()
    assert 'test "double_of_4"' in code
    assert "assert double(3) == 6" in code
    assert "for __b0 in [false, true]" in code

    if HAS_BLOOD:
        proc = _run_blood(blood_file)
        assert proc.returncode == 0, proc.stderr
        assert proc.stdout.strip() == "OK"

        # Also verify the generated Blood `test` block passes `blood test`.
        pkg = tmp_path / "pkg"
        (pkg / "src").mkdir(parents=True)
        (pkg / "package.blood").write_text(
            'Package { name: "app", entry: "main.main" }\n'
        )
        (pkg / "src" / "main.blood").write_text(code)
        tproc = subprocess.run(
            ["blood", "test"], cwd=pkg, capture_output=True, text=True
        )
        assert tproc.returncode == 0, tproc.stderr
        assert "passed=1" in tproc.stdout


def test_postcondition_call_field_access(tmp_path):
    blood_file = _transpile_blood(
        tmp_path,
        "post_field",
        """
        from dataclasses import dataclass
        from py2many.spec import CHECKER, result

        @dataclass
        class Counter:
            value: int

            def add(self, delta: int) -> "Counter":
                if CHECKER.pre:
                    delta >= 0
                if CHECKER.post:
                    result.value == self.value + delta
                return Counter(value=self.value + delta)

        def increment(c: Counter) -> Counter:
            if CHECKER.post:
                result.value == c.value + 1
            return Counter(value=c.value + 1)

        def main():
            c0 = Counter(value=10)
            c1 = increment(c0)
            c2 = c1.add(5)
            print(c1.value)
            print(c2.value)
            print(increment(c2).value)
        """,
    )
    code = blood_file.read_text()
    assert "requires delta >= 0" in code
    assert "ensures { r => r.value == (this.value + delta) }" in code
    assert "ensures { r => r.value == (c.value + 1) }" in code

    if HAS_BLOOD:
        proc = _run_blood(blood_file)
        assert proc.returncode == 0, proc.stderr
        assert proc.stdout.splitlines() == ["11", "16", "17"]
