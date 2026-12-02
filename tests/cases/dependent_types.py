from typing import Annotated

from py2many.spec import DependentType

Uid = Annotated[int, lambda uid: 0 < uid < 1000]
Score = Annotated[int, lambda s: 0 <= s <= 100]
SmallUid = DependentType(int, lambda x: x > 0 and x < 1000)


def get_uid(u: Uid) -> int:
    return u


def make_uid() -> Uid:
    return 42


def score_to_uid(s: Score) -> Uid:
    return s + 1


def show_small_uid(u: SmallUid) -> int:
    return u


def main():
    u: Uid = 42
    s: Score = 85
    print(u)
    print(s)
    print(get_uid(42))
    print(get_uid(u))
    print(get_uid(make_uid()))
    u2: Uid = score_to_uid(s)
    print(u2)
    print(show_small_uid(99))


if __name__ == "__main__":
    main()
