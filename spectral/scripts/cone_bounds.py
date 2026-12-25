"""Rational boxes for the terminal cone inequalities. Arguments use no floats."""

from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")
slo = F(1414213, 1000000)
shi = F(1414214, 1000000)
assert slo * slo < 2 < shi * shi
counts = [0, 0]


def sqrt_up(x):
    return F(isqrt((x * 10**18).__floor__()) + 1, 10**9)


def check(box, depth):
    (a, A), (x, X), (y, Y) = box
    if y > F(829, 1000) * (1 - a) or x > 1 + Y or 10 * a > 2 + Y:
        return
    b = 1 + x
    B = 1 + X
    pl = 2 * slo * b * b / (2 + Y) ** 2
    pu = 2 * shi * B * B / (2 + y) ** 2
    k = b + min(a * (1 - pu), A * (1 - pu))
    m = min(k, pl + min(a * (1 - pl), A * (1 - pl)))
    r = (1 + Y - x) / b
    c = 2 * A + 1 / A - 3 - Y
    cost = 0 if pu <= b else 2 * A * (pu - b) / x if x else 100
    v = (
        k
        - cost
        - Y * Y / (4 * m)
        + min(0, r * (c - max(0, 2 - k) * r))
        + a * pl * y * y / (2 * X * X)
        if m > 0
        else -1
    )
    # isolate compensation, using the improved tangent at d=1 for N>=10
    w = F(74, 100) * b * b / sqrt_up(A * (2 + Y)) + a * pl - 2 * (A + X * r) - F(3, 2) * X
    if m > 0 and v > 0 and w > 0 and (x > 0 or pu <= b):
        counts[0] += 1
        counts[1] = max(counts[1], depth)
        return
    if depth > 44:
        raise AssertionError(([tuple(map(float, i)) for i in box], float(v), float(w)))
    j = max(range(3), key=lambda i: (box[i][1] - box[i][0]) * [7, 1, 2][i])
    lo, hi = box[j]
    mid = (lo + hi) / 2
    for sub in ((lo, mid), (mid, hi)):
        check(box[:j] + [sub] + box[j + 1 :], depth + 1)


check([(F(0), F(262, 1000)), (F(0), F(183, 100)), (F(0), F(83, 100))], 0)
print("PASS boxes", counts[0], "max depth", counts[1])
