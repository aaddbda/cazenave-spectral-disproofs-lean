"""Order sweep by equitable partitions. Float screening, then 60-digit recomputation."""

from collections import defaultdict
from math import sqrt
from pathlib import Path
import numpy as np, mpmath as mp, json

mp.mp.dps = 60
counts = defaultdict(int)
best = {}


def quotient(kind, a, b):
    # Each cell induces a clique. Three or more identical petals may be compressed separately.
    if kind == "two":
        sizes = [1, a, b]
        links = [(0, 1), (0, 2)]
    elif kind == "bridge":
        sizes = [1, 1, a - 1, 1, b - 1]
        links = [(0, i) for i in range(1, 5)] + [(1, 2), (3, 4), (1, 3)]
    elif kind == "delete":
        sizes = [1, 1, 1, a - 2, b]
        links = [(0, i) for i in range(1, 5)] + [(1, 3), (2, 3)]
    elif kind == "many":
        # b equal petals of size a and a final petal of size 1,...,a-1
        k, r = divmod(b, a)
        if not r:
            return [1, b], [(0, 1)], [0, a - 1], [a - 1]
        return [1, k * a, r], [(0, 1), (0, 2)], [0, a - 1, r - 1], [a - 1]
    return sizes, links, [s - 1 for s in sizes], [-1]


def evaluate(kind, a, b, hi=False):
    sizes, links, internal, extra = quotient(kind, a, b)
    idx = [i for i, s in enumerate(sizes) if s]
    links = [(i, j) for i, j in links if i in idx and j in idx]
    d = internal.copy()
    for i, j in links:
        d[i] += sizes[j]
        d[j] += sizes[i]
    sq = mp.sqrt if hi else sqrt
    M = [[0] * len(sizes) for _ in sizes]
    R = 0
    for i in idx:
        M[i][i] = internal[i]
        R += sizes[i] * internal[i] / (2 * sq(d[i] ** 2))
    for i, j in links:
        M[i][j] = M[j][i] = sq(sizes[i] * sizes[j])
        R += sizes[i] * sizes[j] / sq(d[i] * d[j])
    Q = [[M[i][j] for i in idx] for j in idx]
    if hi:
        ev = list(mp.eigsy(mp.matrix(Q), eigvals_only=True))
    else:
        ev = list(np.linalg.eigvalsh(Q))
    t = max(ev[-2], *extra)
    return R - t - sq(2), R, t


def record(kind, a, b, z, test):
    counts[kind] += 1
    if z < -1e-9:
        assert test()[0] >= -mp.mpf("1e-50"), (kind, a, b)
    if kind not in best or z < best[kind][0]:
        best[kind] = z, a, b, test


def regular(N, d, hi=False):
    # Complete range of possible d. Use an upper bound on t.
    sq = mp.sqrt if hi else sqrt
    one = mp.mpf(1) if hi else 1.0
    R = N * d * one / (2 * (d + 1)) + sq(N * one / (d + 1))
    t = max(min(d, N - 2 - d), (d - sq(d * d + 4 * N)) / 2)
    return R - t - sq(2), R, t


if __name__ == "__main__":
    for N in range(2, 200):
        for d in range(N):
            if N * d % 2:
                continue
            record("regular", N, d, regular(N, d)[0], lambda N=N, d=d: regular(N, d, True))
        for a in range(1, N):
            b = N - a
            for kind in ["two", "delete", "bridge", "many"]:
                if kind in ("two", "bridge") and a > b:
                    continue
                if kind == "delete" and a < 2:
                    continue
                if kind == "many" and N // a < 3:
                    continue
                u, v = a, N if kind == "many" else b
                key = "equal" if kind == "two" and u == v else kind
                record(
                    key,
                    u,
                    v,
                    evaluate(kind, u, v)[0],
                    lambda k=kind, u=u, v=v: evaluate(k, u, v, True),
                )
    report = {}
    for name, (_, a, b, fn) in best.items():
        z, R, t = fn()
        assert z >= -mp.mpf("1e-50")
        report[name] = dict(
            tested=counts[name], args=[a, b], slack=str(z), R=str(R), t_or_bound=str(t)
        )
        print(name, counts[name], a, b, mp.nstr(z, 14))
    Path("receipts/cones.json").write_text(json.dumps(report, indent=2) + "\n")
