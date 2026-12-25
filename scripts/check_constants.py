"""Integer/rational cross-checks for the proofs in the note."""

from fractions import Fraction as F
from math import isqrt
from functools import lru_cache

K = 10**16


@lru_cache(None)
def low(x, y=1):
    return isqrt(x * K * K // y)


def sqrt_lo(x, y=1):
    return F(low(x, y), K)


def sqrt_hi(x, y=1):
    return F(low(x, y) + 1, K)


def partitions(n, cap):
    if n == 0:
        yield ()
        return
    for u in range(min(n, cap), 0, -1):
        for rest in partitions(n - u, u):
            yield (u,) + rest


def check():
    log3 = sum(F(2, 2 ** (2 * j + 1) * (2 * j + 1)) for j in range(7))
    assert 1 + 8 / sqrt_lo(6601) < F(10986, 10000) < log3
    assert F(30, 16) / F(271, 100) < F(693, 1000)
    assert F(5) / F(271, 100) < F(19, 10)
    for D in [4, 5, 6]:
        h = (1 + sqrt_lo(2)) / 2 - F(3, 2 * (D + 1))
        assert 2 * h + h * h / D > 2
    h = 2 * (sqrt_lo(2) - F(7, 6))
    assert 2 * h + h * h / 5 > 1
    assert F(1, 2) * sqrt_lo(5) - (2 - sqrt_lo(2)) > F(1, 2)
    assert 2 * sqrt_lo(5, 6) - (3 - sqrt_lo(3)) > F(1, 2)
    assert 3 - (1 + 2 * sqrt_hi(2)) * 2 + 1 - 3 * sqrt_hi(2) + 6 * sqrt_lo(2) > 0
    print("PASS rational bounds in rows 1, 2, 3, 4, 10, 20")
    total = equal = 0
    for n in range(2, 41):
        for parts in partitions(n, n):
            if len(parts) < 2:
                continue
            total += 1
            a, b = parts[:2]
            if len(parts) == 2 and a == b:
                equal += 1
                continue
            # T is rounded down. Compare on the scale K.
            T = (n - len(parts) + 2) * (K // 2) + sum(low(p, n) for p in parts) - low(2) - 1
            assert T * T >= a * b * K * K, parts
            if T < a * K and len(parts) > 2:
                assert T * (T - parts[2] * K) >= sum(parts[2:]) * K * K, parts
    print(
        "PASS petal partitions with 2..40 base vertices:",
        total,
        "including exact equal pairs:",
        equal,
    )


if __name__ == "__main__":
    check()
