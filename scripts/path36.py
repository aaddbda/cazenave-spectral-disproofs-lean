"""Row 36. Uses only stdlib + mpmath. Check full graphs and the exact integer transition."""

import hashlib, json, sys
from pathlib import Path
from collections import deque
import mpmath as mp

mp.mp.dps = 60


def compare(n):
    m = n - 2
    assert m >= 2 and 577 * m - 32 > 0
    d = (577 * m - 32) ** 2 - 2 * (408 * m) ** 2
    assert d == m * (m - 36928) + 1024
    return d


def path(n):
    return [list(range(max(i - 1, 0), i)) + list(range(i + 1, min(i + 2, n))) for i in range(n)]


def check(rows):
    n = len(rows)
    assert n >= 4 and n % 2 == 0
    for i, row in enumerate(rows):
        assert len(set(row)) == len(row) and all(
            type(v) == int and v != i and 0 <= v < n and i in rows[v] for v in row
        )
    ds = list(map(len, rows))
    assert max(ds) == 2 and ds.count(1) == 2 and ds.count(2) == n - 2

    def bfs(root):
        dist = [-1] * n
        dist[root] = 0
        q = deque([root])
        while q:
            u = q.popleft()
            for w in rows[u]:
                if dist[w] < 0:
                    dist[w] = dist[u] + 1
                    q.append(w)
        assert min(dist) == 0
        return dist

    a, b = [i for i, d in enumerate(ds) if d == 1]
    da, db = bfs(a), bfs(b)
    assert da[b] == n - 1
    rad = min(map(max, da, db))
    assert rad == n // 2 and max(bfs(da.index(rad))) == rad
    R = mp.fsum(1 / mp.sqrt(ds[i] * ds[j]) for i in range(n) for j in rows[i] if i < j)
    # Evaluate the vertex maximum on the set of attained degrees.
    delta = max(mp.root(mp.mpf(d) / (n - d), 4) for d in set(ds))
    slack = R + delta - rad
    assert mp.almosteq(R, mp.mpf(n - 3) / 2 + mp.sqrt(2))
    assert (slack < 0) == (compare(n) > 0) == (n >= 36930)
    sha = hashlib.sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest()
    return dict(
        row=36,
        n=n,
        rad=rad,
        R=mp.nstr(R, 55),
        correction=mp.nstr(delta, 55),
        slack=mp.nstr(slack, 55),
        integer_test=compare(n),
        sha256=sha,
        adj=rows,
    )


def run():
    output = Path("receipts/path36.json")
    assert all(compare(n) < 0 for n in range(4, 36930, 2))
    if "--write" in sys.argv:
        data = dict(
            dps=60, control=check(path(36928)), hits=[check(path(n)) for n in (36930, 36932)]
        )
        output.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    data = json.loads(output.read_text())
    samples = [data["control"]] + data["hits"]
    assert [r["n"] for r in samples] == [36928, 36930, 36932]
    for r in samples:
        assert check(r["adj"]) == r
        print(
            "n",
            r["n"],
            "integer_test",
            r["integer_test"],
            "slack",
            r["slack"],
            "sha256",
            r["sha256"],
        )
    print("PASS row 36, two counterexamples and a control, dps=60")


if __name__ == "__main__":
    run()
