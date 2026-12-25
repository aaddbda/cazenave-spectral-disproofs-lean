"""Parameterized 60-digit screens. Keys ending in 'bound' use one-sided bounds."""

from pathlib import Path
from collections import defaultdict
from itertools import product
import json
import sympy as sy
import mpmath as mp

mp.mp.dps = 60
sqrt, cos, log, pi = mp.sqrt, mp.cos, mp.log, mp.pi


def Q(x, y=1):
    return mp.mpf(x) / y


out = defaultdict(lambda: dict(count=0, max_order=0))


def test(key, n, args, slack):
    if n > 100000:
        return
    s = out[key]
    s["count"] += 1
    s["max_order"] = max(n, s["max_order"])
    assert slack >= -mp.mpf("1e-50"), (key, n, args, slack)
    if "min" not in s or slack < mp.mpf(s["min"]):
        s.update(min=str(slack), order=n, args=args)


def tail(d, L):
    return 1 / sqrt(d) if L == 1 else 1 / sqrt(2 * d) + Q(L - 2, 2) + 1 / sqrt(2)


grid = list(range(1, 21)) + [
    30,
    50,
    80,
    100,
    200,
    400,
    800,
    1000,
    2000,
    5000,
    10000,
    25000,
    32768,
    36930,
    49999,
    50000,
    70000,
    90000,
    99997,
    99998,
    99999,
    100000,
]
for n in grid:
    if n >= 3:
        test("1.star", n, [n], sqrt(n - 1) ** 2 - (n - 1))
    if n >= 4:
        R = Q(n - 3, 2) + sqrt(2)
        r = n // 2
        rho = 2 * cos(pi / (n + 1))
        t = 2 * cos(2 * pi / (n + 1))
        test("11.path", n, [n], 1 + R - log(rho) - r)
        test("22.path", n, [n], 2 * R - log(rho) - (n - 1))
        test("15.path", n, [n], R * (1 + sqrt(rho)) - (n - n % 2))
        test("20.path", n, [n], 2 + R ** (t / 2) - r)
        k = n - 2 * (n % 4 == 0)
        t = 2 * cos(2 * pi / n)
        test("4.cycle", n, [n, k], 1 + Q(k) ** (t / 2) - r)
        test("20.cycle", n, [n], 2 + Q(n, 2) ** (t / 2) - r)
        test("15.cycle", n, [n, k], Q(n, 2) * (1 + sqrt(2)) - k)
        for b in [2, 3, 4, 5, 10, 20, 100, 1000, 10000]:
            test("4.blowup", n * b, [n, b, k], 1 + Q(k) ** (max(0, t * b) / 2) - max(r, 2))
            test("20.blowup", n * b, [n, b], 2 + Q(n * b, 2) ** (max(0, t * b) / 2) - max(r, 2))
        if n % 2 == 0 and n >= 6:
            m = n // 2
            R = 2 / sqrt(2) + (m - 2) / sqrt(3) + 2 / sqrt(6) + Q(m - 3, 3)
            test("15.comb.bound", n, [m], R * (1 + sqrt(Q(2 * (n - 1), n))) - n)
    if n >= 3:
        q = n
        R = 2 + (q - 1) * sqrt(2)
        test("20.square_chain.bound", 3 * q + 1, [q], 2 + R ** cos(pi / q) - q)
for a in grid:
    for b in sorted(set(grid + [100000 - a, 99999 - a, 99998 - a])):
        if b <= 0:
            continue
        if a + b + 2 <= 100000:
            n = a + b + 2
            t = sqrt(2 * a * b / (n - 1 + sqrt((n - 1) ** 2 - 4 * a * b)))
            R = a / sqrt(a + 1) + b / sqrt(b + 1) + 1 / sqrt((a + 1) * (b + 1))
            test("1.double_star", n, [a, b], R**2 - t - (n - 1))
        if a + b + 1 <= 100000 and a >= 2 and b >= 2:
            R = a / sqrt(a + 1) + tail(a + 1, b)
            test("1.broom.bound", a + b + 1, [a, b], R**2 - 2 * cos(pi / (b + 1)) - a - b)
        if a + b <= 100000 and a >= 3:
            R = b / sqrt(a + b - 1) + sqrt(Q(a - 1, a + b - 1)) + Q(a - 2, 2)
            Qmat = mp.matrix(
                [[0, sqrt(a - 1), sqrt(b)], [sqrt(a - 1), a - 2, 0], [sqrt(b), 0, 0]]
            )
            t = mp.eigsy(Qmat, eigvals_only=True)[1]
            test("1.clique_leaves", a + b, [a, b], R**2 - t - (a + b - 1))
            R = Q(a - 2, 2) + sqrt(Q(a - 2, a - 1)) + tail(a - 1, b)
            r = (b + 3) // 2
            test("10.dense_tail.bound", a + b, [a, b], 2 * R - log(r) - (a - 1))
            R = 2 / sqrt(6) + Q(a - 2, 2) + tail(3, b)
            D = b + a // 2
            r = max(a // 2, (D + 1) // 2)
            test("11.lollipop.bound", a + b, [a, b], 1 + R - log(3) - r)
            test("22.lollipop.bound", a + b, [a, b], 2 * R - log(3) - D)
            test("15.lollipop.bound", a + b, [a, b], R * (1 + sqrt(2)) - a - b)
        if a >= 2 and b >= 2 and a * b + 1 <= 100000:
            R = sqrt(Q(a, 2)) + a * (Q(b - 2, 2) + 1 / sqrt(2))
            test("11.spider.bound", a * b + 1, [a, b], 1 + R - log(sqrt(2 * a)) - b)
            test("22.spider.bound", a * b + 1, [a, b], 2 * R - log(sqrt(2 * a)) - 2 * b)
        if a >= 3 and b >= 3 and 2 * a + b - 1 <= 100000:
            R = 2 * (Q(a - 2, 2) + sqrt(Q(a - 1, a))) + 2 / sqrt(2 * a) + Q(b - 2, 2)
            test("10.barbell.bound", 2 * a + b - 1, [a, b], 2 * R - log((b + 3) // 2) - a)
        if a > b >= 2 and a * b % 2 == 0 and a < 100000:
            R = Q(a, 2) - Q(1, b) + 2 / sqrt(2 * b)
            test(
                "15.subdiv_regular.bound",
                a + 1,
                [a, b],
                R * (1 + sqrt(Q(a * b + 2, a + 1))) - a - 1,
            )
# Exact ranks and spectral multiplicities for distance-regular and Cayley controls.
for n in range(4, 21):
    A = sy.Matrix(n, n, lambda i, j: int((i - j) % n in [1, n - 1]))
    assert A.rank() == n - 2 * (n % 4 == 0)
    if n <= 10:
        B = sy.kronecker_product(A, sy.ones(2, 2))
        assert B.rank() == A.rank()
    if n % 2 == 0:
        C = sy.Matrix(n, n, lambda i, j: int(i != j and i // 2 != j // 2))
        assert C.rank() == n // 2
        test("4.cocktail", n, [n, C.rank()], Q(0))
for d in [3, 4, 5]:
    v = list(product([0, 1], repeat=d))
    A = sy.Matrix([[int(sum(a != b for a, b in zip(x, y)) == 1) for x in v] for y in v])
    k = A.rank()
    assert sorted(A.eigenvals(), reverse=True)[1] == d - 2
    test("4.hypercube", len(v), [d, k], 1 + Q(k) ** Q(d - 2, 2) - d)
for key in sorted(out):
    v = out[key]
    print(key, v["count"], v["max_order"], v["args"], mp.nstr(mp.mpf(v["min"]), 12))
Path("receipts/families.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
