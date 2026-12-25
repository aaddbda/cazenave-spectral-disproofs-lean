"""Exact rational arithmetic for the path argument (rows 11 and 22)."""

if not __debug__:
    raise RuntimeError("Do not disable assertions.")
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
import json

S = 10**12


@lru_cache(None)
def lo(x):
    return F(isqrt(x * S * S), S)


def hi(x):
    return lo(x) + F(1, S)


def logupper(k):
    def series(x):
        z = (x - 1) / (x + 1)
        assert 0 <= z <= F(1, 3)
        return sum(2 * z ** (2 * i + 1) / (2 * i + 1) for i in range(20)) + 2 * z**41 / (
            41 * (1 - z * z)
        )

    r = k.bit_length() - 1
    return r * series(F(2)) + series(F(k, 2**r))


stats = {}


def check(name, val, at):
    assert val > 0, (name, val, at)
    if name not in stats or val < stats[name][0]:
        stats[name] = val, at


def local(K, d, t):
    # Lower bound after multiplication by sqrt(K).
    base = (d - t) * (2 / hi(d) - 1 / lo(K))
    if not t:
        return base
    end = lo(2) * lo(K) / hi(d) - (2 - lo(2))
    if K == 2:
        return base + t * end

    # The remaining function is concave in 1/sqrt(p), so check both ends.
    def val(p):
        b = 1 / hi(d) - 1 / (lo(p) + lo(2))
        return 2 * b * (lo(K) / hi(p) if b >= 0 else hi(K) / lo(p))

    other = min(val(3), val(K))
    return base + t * min(end, other)


bonus = 4 - 2 * hi(2)
table = []
for k in range(2, 34):
    L = [(local(k, d, t), d, t) for d in range(1, k + 1) for t in range(min(d, 4) + 1)]
    u = min(L)[0]
    assert u > 0
    w = min(v for v, d, t in L if d > 1)
    logk = logupper(k)
    check("diameter", bonus + (k - 2) * u - hi(k) * logk, k)
    if k in (4, 5, 6, 7):
        check("radius with nonleaf", bonus + (k - 2) * u + w - 2 * hi(k) * logk, k)
        check("radius with only leaves", bonus + (k - 1) * u - hi(k) * logupper(3 * k - 2), k)
    else:
        check("radius", bonus + (k - 1) * u - 2 * hi(k) * logk, k)
    table.append([k, str(u), str(w)])
c = F(162, 100)
check("all degrees at 18", F(table[16][1]) - c, 18)
alpha = F(6, 1000)
for d in range(1, 9):
    for t in range(min(d, 4) + 1):
        check("small off-path degree", local(18, d, t) - c, [d, t])
assert (9 - 4) / hi(9) > c
# Four values of p suffice after factoring (p-2)*B^2.
assert 6 - 2 - hi(2) * hi(6) > 0
for p in range(3, 7):
    check(
        "tail",
        alpha * ((1225 - 4) / hi(1225) - c) - F(4 * (p - 2), p) / (lo(p) + lo(2)) ** 2,
        p,
    )
# On each interval bound the convex correction in the coefficient by
# its right endpoint. Maximize the remaining concave quadratic exactly.
# (p-2)*B decreases once p+2 >= sqrt(2*d). For d<1225 test through 48.
assert 50**2 > 2 * 1224
for d in range(10, 1225):
    cap = 1 / lo(max(18, d))
    for p in range(3, 49):
        b = 2 / lo(p) * max(0, 1 / (lo(p) + lo(2)) - 1 / hi(d))
        if not b:
            continue

        def upper(l, r):
            A = (d - 4) * (2 / hi(d) - r) - c
            assert A > 0
            x = min(r, max(l, 2 * b / A))
            return (p - 2) * x * (b - A * x / 4)

        val = upper(F(0), cap)
        if val >= alpha:
            val = max(upper(cap * j / 32, cap * (j + 1) / 32) for j in range(32))
        check("deficit", alpha - val, [d, p])
check("layer sum", 59 - 14 * hi(18) / lo(13) * (2 + hi(31) / lo(13)), None)
check("large radius", (c - 59 * alpha) * 33 - 2 * hi(34) * logupper(34), 34)
check("large diameter", (c - 59 * alpha) * 32 - hi(34) * logupper(34), 34)
for k, (v, idx) in stats.items():
    print(k, idx, "margin", float(v))
Path("receipts/path_bounds.json").write_text(
    json.dumps(
        dict(margins={k: [str(v), idx] for k, (v, idx) in stats.items()}, small=table), indent=2
    )
    + "\n"
)
