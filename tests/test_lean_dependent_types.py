"""Tests for Lean 4 dependent types (#804).

Covers both ``typing.Annotated[T, lambda x: pred]`` and the alternative
``py2many.spec.DependentType(T, lambda x: pred)`` syntax, verifying:
- Generated Lean 4 subtype definitions and call/return/assignment lifting.
- Valid values (within bounds) pass Lean 4 type checking.
- Invalid values (e.g. > 1000 for ``0 < uid < 1000``) fail Lean 4 type checking
  with an ``omega`` proof failure.
"""

from pathlib import Path
from textwrap import dedent
from unittest.mock import Mock

import pytest

from py2many.cli import _get_all_settings
from py2many.cli import _run as run
from py2many.cli import _transpile
from py2many.process_helpers import find_executable


def _transpile_lean(source: str, filename: str = "dep_case.py") -> str:
    settings = _get_all_settings(Mock(indent=4))["lean"]
    outputs, successful = _transpile(
        [Path(filename)],
        [dedent(source).lstrip()],
        settings,
        _suppress_exceptions=None,
    )
    assert successful == [Path(filename)]
    return outputs[0]


def _lean_typecheck(source: str, tmp_path: Path, name: str = "dep_case"):
    lean_exe = find_executable("lean")
    if not lean_exe:
        pytest.skip("lean not available")

    lean_code = _transpile_lean(source, filename=f"{name}.py")
    lean_file = tmp_path / f"{name}.lean"
    lean_file.write_text(lean_code, encoding="utf-8")

    proc = run([lean_exe, str(lean_file)], capture_output=True, text=True)
    return lean_code, proc


class TestLeanDependentTypeTranspilation:
    def test_annotated_definition_and_call_lifting(self):
        code = _transpile_lean(
            """
            from typing import Annotated

            Uid = Annotated[int, lambda uid: 0 < uid < 1000]

            def get_uid(u: Uid) -> int:
                return u

            def main():
                u: Uid = 42
                print(get_uid(42))
                print(get_uid(u))
            """
        )
        assert "def Uid := { uid : Nat // 0 < uid ∧ uid < 1000 }" in code
        assert "def get_uid (u : Uid) : Nat := u.val" in code
        assert "let u : Uid := ⟨42, by omega⟩" in code
        assert "(get_uid ⟨42, by omega⟩)" in code
        assert "(get_uid u)" in code

    def test_dependent_type_alternative_syntax(self):
        code = _transpile_lean(
            """
            from py2many.spec import DependentType

            Uid = DependentType(int, lambda x: x > 0 and x < 1000)

            def get_uid(u: Uid) -> int:
                return u

            def main():
                print(get_uid(42))
            """
        )
        assert "def Uid := { x : Nat // x > 0 ∧ x < 1000 }" in code
        assert "(get_uid ⟨42, by omega⟩)" in code

    def test_negative_bound_widens_base_to_int(self):
        code = _transpile_lean(
            """
            from typing import Annotated

            Temp = Annotated[int, lambda t: -273 <= t <= 1000]

            def main():
                t: Temp = -10
                print(t)
            """
        )
        assert "def Temp := { t : Int // (-273 : Int) ≤ t ∧ t ≤ 1000 }" in code

    def test_return_dependent_type_lifting(self):
        code = _transpile_lean(
            """
            from typing import Annotated

            Uid = Annotated[int, lambda uid: 0 < uid < 1000]

            def make_uid() -> Uid:
                return 42

            def id_uid(u: Uid) -> Uid:
                return u
            """
        )
        assert "def make_uid : Uid := ⟨42, by omega⟩" in code
        assert "def id_uid (u : Uid) : Uid := u" in code

    def test_dataclass_with_dependent_field_skips_deriving(self):
        code = _transpile_lean(
            """
            from dataclasses import dataclass
            from typing import Annotated

            Uid = Annotated[int, lambda uid: 0 < uid < 1000]

            @dataclass
            class User:
                uid: Uid
                name: str

            def main():
                u = User(42, "alice")
                print(u.uid)
            """
        )
        assert "structure User where" in code
        assert "deriving BEq, Repr" not in code
        assert "uid := ⟨42, by omega⟩" in code
        assert "u.uid.val" in code


VALID_LEAN_CASES = {
    "pass_valid_literals_and_boundaries": """
        from typing import Annotated

        Uid = Annotated[int, lambda uid: 0 < uid < 1000]

        def get_uid(u: Uid) -> int:
            return u

        def main():
            print(get_uid(1))
            print(get_uid(42))
            print(get_uid(999))
    """,
    "pass_dependent_type_alt_syntax": """
        from py2many.spec import DependentType

        Uid = DependentType(int, lambda x: x > 0 and x < 1000)

        def get_uid(u: Uid) -> int:
            return u

        def main():
            u: Uid = 42
            print(get_uid(42))
            print(get_uid(u))
    """,
    "forward_return_and_convert_subtypes": """
        from typing import Annotated

        Uid = Annotated[int, lambda uid: 0 < uid < 1000]
        Score = Annotated[int, lambda s: 0 <= s <= 100]

        def get_uid(u: Uid) -> int:
            return u

        def id_uid(u: Uid) -> Uid:
            return u

        def make_uid() -> Uid:
            return 42

        def score_to_uid(s: Score) -> Uid:
            return s + 1

        def main():
            u: Uid = 42
            s: Score = 100
            print(get_uid(id_uid(u)))
            print(get_uid(make_uid()))
            print(make_uid())
            u2: Uid = score_to_uid(s)
            print(u2)
    """,
    "guarded_runtime_value": """
        from typing import Annotated

        Uid = Annotated[int, lambda uid: 0 < uid < 1000]

        def get_uid(u: Uid) -> int:
            return u

        def checked_uid(n: int) -> int:
            if 0 < n < 1000:
                return get_uid(n)
            return 0

        def main():
            print(checked_uid(500))
    """,
    "dataclass_field_valid_value": """
        from dataclasses import dataclass
        from typing import Annotated

        Uid = Annotated[int, lambda uid: 0 < uid < 1000]

        @dataclass
        class User:
            uid: Uid
            name: str

        def get_uid(u: Uid) -> int:
            return u

        def main():
            user = User(42, "alice")
            print(user.uid)
            print(get_uid(user.uid))
    """,
    "mutable_reassignment_valid": """
        from typing import Annotated

        Uid = Annotated[int, lambda uid: 0 < uid < 1000]

        def main():
            u: Uid = 42
            u = 500
            print(u)
    """,
    "negative_bound_valid": """
        from typing import Annotated

        Temp = Annotated[int, lambda t: -273 <= t <= 1000]

        def check_temp(t: Temp) -> int:
            return 0

        def main():
            t1: Temp = -10
            t2: Temp = 20
            print(check_temp(-273))
            print(check_temp(1000))
            print(t1)
            print(t2)
    """,
    "enum_list_literal": """
        from dataclasses import dataclass
        from enum import IntEnum
        from typing import List

        class Color(IntEnum):
            RED = 1
            BLUE = 2

        @dataclass
        class Palette:
            colors: List[Color]

        def make_palette() -> Palette:
            return Palette(colors=[Color.RED, Color.BLUE])

        def main():
            p = make_palette()
            print(len(p.colors))
    """,
    "nested_struct_with_dependent_field": """
        from dataclasses import dataclass
        from py2many.spec import CHECKER, DependentType

        StepBudget = DependentType(int, lambda b: 0 < b <= 4096)

        @dataclass
        class Budget:
            steps: StepBudget

        @dataclass
        class Counter:
            value: int

            if CHECKER.invariant:
                value >= 0

        @dataclass
        class Component:
            budget: Budget
            counter: Counter

        def main():
            c = Component(budget=Budget(steps=128), counter=Counter(value=1))
            print(c.budget.steps)
            print(c.counter.value)
    """,
    "postcondition_call_field_access": """
        from dataclasses import dataclass
        from py2many.spec import CHECKER, result

        @dataclass
        class Box:
            value: int

            def add(self, delta: int) -> "Box":
                if CHECKER.pre:
                    delta >= 0
                if CHECKER.post:
                    result.value == self.value + delta
                return Box(value=self.value + delta)

        def increment(b: Box) -> Box:
            if CHECKER.post:
                result.value == b.value + 1
            return Box(value=b.value + 1)

        def main():
            b0 = Box(value=10)
            b1 = increment(b0)
            b2 = b1.add(5)
            print(b1.value)
            print(b2.value)
            print(increment(b2).value)
    """,
}


INVALID_LEAN_CASES = {
    "pass_1001_to_function": """
        from typing import Annotated

        Uid = Annotated[int, lambda uid: 0 < uid < 1000]

        def get_uid(u: Uid) -> int:
            return u

        def main():
            print(get_uid(1001))
    """,
    "pass_5000_to_function": """
        from typing import Annotated

        Uid = Annotated[int, lambda uid: 0 < uid < 1000]

        def get_uid(u: Uid) -> int:
            return u

        def main():
            print(get_uid(5000))
    """,
    "pass_boundary_1000_to_function": """
        from typing import Annotated

        Uid = Annotated[int, lambda uid: 0 < uid < 1000]

        def get_uid(u: Uid) -> int:
            return u

        def main():
            print(get_uid(1000))
    """,
    "pass_boundary_0_to_function": """
        from typing import Annotated

        Uid = Annotated[int, lambda uid: 0 < uid < 1000]

        def get_uid(u: Uid) -> int:
            return u

        def main():
            print(get_uid(0))
    """,
    "pass_1001_dependent_type_alt": """
        from py2many.spec import DependentType

        Uid = DependentType(int, lambda x: x > 0 and x < 1000)

        def get_uid(u: Uid) -> int:
            return u

        def main():
            print(get_uid(1001))
    """,
    "assign_1001_to_uid": """
        from typing import Annotated

        Uid = Annotated[int, lambda uid: 0 < uid < 1000]

        def main():
            u: Uid = 1001
            print(u)
    """,
    "reassign_1001_to_uid": """
        from typing import Annotated

        Uid = Annotated[int, lambda uid: 0 < uid < 1000]

        def main():
            u: Uid = 42
            u = 1001
            print(u)
    """,
    "return_1001_from_uid_fn": """
        from typing import Annotated

        Uid = Annotated[int, lambda uid: 0 < uid < 1000]

        def bad_uid() -> Uid:
            return 1001

        def main():
            print(bad_uid())
    """,
    "dataclass_field_1001": """
        from dataclasses import dataclass
        from typing import Annotated

        Uid = Annotated[int, lambda uid: 0 < uid < 1000]

        @dataclass
        class User:
            uid: Uid
            name: str

        def main():
            user = User(1001, "bob")
            print(user.uid)
    """,
    "wide_guard_allows_value_gt_1000": """
        from typing import Annotated

        Uid = Annotated[int, lambda uid: 0 < uid < 1000]

        def get_uid(u: Uid) -> int:
            return u

        def checked_uid(n: int) -> int:
            if 0 < n < 2000:
                return get_uid(n)
            return 0

        def main():
            print(checked_uid(500))
    """,
    "negative_bound_gt_1000": """
        from typing import Annotated

        Temp = Annotated[int, lambda t: -273 <= t <= 1000]

        def check_temp(t: Temp) -> int:
            return 0

        def main():
            print(check_temp(1001))
    """,
}


class TestLeanDependentTypeChecking:
    @pytest.mark.parametrize("case_name", list(VALID_LEAN_CASES.keys()))
    def test_lean_dependent_type_valid_passes(self, case_name: str, tmp_path: Path):
        lean_code, proc = _lean_typecheck(
            VALID_LEAN_CASES[case_name], tmp_path, name=case_name
        )
        assert proc.returncode == 0, (
            f"Expected Lean 4 type check to succeed for {case_name}.\n"
            f"Generated Lean:\n{lean_code}\n"
            f"stdout:\n{proc.stdout}\n"
            f"stderr:\n{proc.stderr}"
        )

    @pytest.mark.parametrize("case_name", list(INVALID_LEAN_CASES.keys()))
    def test_lean_dependent_type_invalid_fails(self, case_name: str, tmp_path: Path):
        lean_code, proc = _lean_typecheck(
            INVALID_LEAN_CASES[case_name], tmp_path, name=case_name
        )
        output = proc.stdout + proc.stderr
        assert proc.returncode != 0, (
            f"Expected Lean 4 type check to FAIL for {case_name}, but it succeeded!\n"
            f"Generated Lean:\n{lean_code}"
        )
        assert "omega could not prove the goal" in output, (
            f"Expected omega proof failure for {case_name}, got:\n{output}\n"
            f"Generated Lean:\n{lean_code}"
        )
