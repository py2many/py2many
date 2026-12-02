from typing import Callable, Dict, List, Set, Optional
from ctypes import c_int8 as i8, c_int16 as i16, c_int32 as i32, c_int64 as i64
from ctypes import c_uint8 as u8, c_uint16 as u16, c_uint32 as u32, c_uint64 as u64
import sys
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


def main_func():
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
    main_func()
