def in_range(low: int, x: int, high: int) -> bool:
    return low < x < high


if __name__ == "__main__":
    a = 1
    b = 5
    c = 10
    if a < b < c:
        print("b is between a and c")
    if not (a < c < b):
        print("c is not between a and b")
    if a < b < c < 20:
        print("increasing")
    if c < b < a or a < b <= 5:
        print("either")
    # Must be false because of the second comparison
    if in_range(1, 10, 10):
        print("10 is in range")
    else:
        print("10 is not in range")
    if in_range(1, 5, 10):
        print("5 is in range")
    i = 1
    while a <= i < b:
        i += 1
    print(i)
