"""Independent quotient calculation for Cazenave row 10. No dense matrix of order M."""

import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 60


def example(a):
    m = a * a
    # Equitable classes: ordinary clique, both attachment sets, hubs, leaves.
    size = [m - 2 * a, 2 * a, 2, 2]
    B = [[m - 2 * a - 1, 2 * a, 0, 0], [m - 2 * a, 2 * a - 1, 1, 0], [0, a, 0, 1], [0, 0, 1, 0]]
    d = list(map(sum, B))
    assert d == [m - 1, m, a + 1, 1]
    Q = mp.matrix(4)
    R = mp.mpf(0)
    for i in range(4):
        for j in range(4):
            assert size[i] * B[i][j] == size[j] * B[j][i]
            R += size[i] * B[i][j] / (2 * mp.sqrt(d[i] * d[j]))
            Q[i, j] = mp.sqrt(B[i][j] * B[j][i])
    rho = mp.eigsy(Q, eigvals_only=True)[3]
    q = mp.mpf(m - 2 * a)
    direct = q * (q - 1) / (2 * (m - 1)) + 2 * a * q / mp.sqrt(m * (m - 1))
    direct += mp.mpf(2 * a) * (2 * a - 1) / (2 * m) + 4 / mp.sqrt(a + 1)
    assert abs(R - direct) < mp.mpf("1e-47")
    assert rho >= m - 1 and 2 * R <= m + 8 / mp.sqrt(a + 1)
    slack = 2 * R - rho - mp.log(3)
    if a >= 10000:
        assert slack < -mp.mpf(".0186")
    print(a, m + 4, mp.nstr(slack, 20))
    return dict(
        a=a,
        n=m + 4,
        M=m,
        cell_sizes=size,
        quotient=B,
        degrees=d,
        r=3,
        D=5,
        R=str(R),
        rho=str(rho),
        slack=str(slack),
    )


rows = [
    example(a) for a in [100, 300, 5000, 6400, 6500, 6600, 6700, 7000, 10000, 20000, 100000]
]
Path("receipts/fan10.json").write_text(json.dumps(rows, indent=2) + "\n")
