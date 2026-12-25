"""Row 1 on orders 2..5 by integer arithmetic and Descartes' rule."""

from itertools import combinations, permutations
from math import isqrt
from fractions import Fraction
from collections import Counter


# For a real-rooted polynomial, sign changes count strictly positive roots.
def above(n, edges, u):
    # Return number of eigenvalues > u by det((z+u)I-A), coefficients ascending.
    coeff = [0] * (n + 1)
    for p in permutations(range(n)):
        if any(i != j and (min(i, j), max(i, j)) not in edges for i, j in enumerate(p)):
            continue
        inv = sum(p[i] > p[j] for i, j in combinations(range(n), 2))
        k = sum(i == j for i, j in enumerate(p))
        from math import comb

        for j in range(k + 1):
            coeff[j] += (-1) ** (inv + n - k) * comb(k, j) * u ** (k - j)
    signs = [c > 0 for c in coeff if c]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def check(n):
    pairs = list(combinations(range(n), 2))
    stats = Counter()
    for bits in range(1 << len(pairs)):
        edges = {e for j, e in enumerate(pairs) if bits >> j & 1}
        seen = {0}
        for _ in range(n):
            for i, j in edges:
                if i in seen or j in seen:
                    seen.update([i, j])
        if len(seen) < n:
            continue
        d = [sum(i in e for e in edges) for i in range(n)]
        if max(d) == n - 1 and len(edges) == n - 1:
            stats["star"] += 1
            continue
        scale = 10**6
        R = sum(isqrt(scale**2 // (d[i] * d[j])) for i, j in edges)
        u = Fraction(R**2, scale**2) - n + 1
        assert above(n, edges, u) <= 1
        stats["nonstar"] += 1
    return stats


if __name__ == "__main__":
    for n, c in zip(range(2, 6), [1, 4, 38, 728]):
        s = check(n)
        assert sum(s.values()) == c
        print(n, dict(s), "PASS")
