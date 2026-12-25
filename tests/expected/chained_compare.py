from typing import Callable, Dict, List, Set, Optional
from ctypes import c_int8 as i8, c_int16 as i16, c_int32 as i32, c_int64 as i64
from ctypes import c_uint8 as u8, c_uint16 as u16, c_uint32 as u32, c_uint64 as u64
import sys


def in_range(low: int, x: int, high: int) -> bool:
    return low < x < high


if __name__ == "__main__":
    a: int = 1
    b: int = 5
    c: int = 10
    if a < b < c:
        print("b is between a and c")
    if not a < c < b:
        print("c is not between a and b")
    if a < b < c < 20:
        print("increasing")
    if c < b < a or a < b <= 5:
        print("either")
    if in_range(1, 10, 10):
        print("10 is in range")
    else:
        print("10 is not in range")
    if in_range(1, 5, 10):
        print("5 is in range")
    i: int = 1
    while a <= i < b:
        i += 1
    print(i)
