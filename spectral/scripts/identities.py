if not __debug__: raise RuntimeError("Enable assertions")
import sympy as s

a, X, Y, Z, L, b, p = s.symbols("a X Y Z L b p")
U = 1 / a
t = U - 1
N = U * (2 + Y)
d = U * X
j = U * Z
B = 1 + X
beta = B * U
g = U - j
Q = beta**2 + g**2 + (L * U) ** 2
q = Q - b
assert (
    s.simplify(
        (Q - (beta - 1) ** 2 - (g - 1) ** 2 - 2 * N + 2) / U**2 - (L**2 + 2 * a * (X - Y - Z))
    )
    == 0
)
# 2T beta^2 >= 2 beta(q-N)-(g-1)(q-b)-(beta-g) beta h
# =(beta+1)q-2beta N+(g-1)b+(d+j)(q-beta h)
E = (beta + 1) * q - 2 * beta * N + (g - 1) * b - 2 * t * beta**2 + p * (N**2 / 2 - q)
Y0 = j * Q + d * j * (U * t - N) - d * U * L * (U * Y + 2 * j) - (j + d / 2) * b
K = B + a * (1 - p)
e = L**2 + 2 * a * (X - Y - Z)
D = a + p * (1 - a)
C = 2 * a + 1 / a - 3 - Y
target = (
    K * X**2
    + (B - p) * e
    + D * L**2
    + a * p * Y**2 / 2
    - X * L * Y
    + (K - 2) * Z**2
    + X * Z * C
    + Z**3
    + Z * (X - L) ** 2
)
assert 0 == (s.factor(E + Y0 - U**3 * target + b * (2 + 3 * d / 2 + 2 * j - p)))
h, M = s.symbols("h M")
num = (d + j) * q - d * beta * (q + N * (j + M) - (U + M) * t * j) / (beta + M)
assert 0 == (
    s.factor(
        num
        - (
            j * q
            + d * beta * j * ((U + M) * t - N) / (beta + M)
            + d * M * (q - beta * N) / (beta + M)
        )
    )
)
assert 0 == s.factor(beta * N - Q - ((1 + X) * Y + 2 * Z - X**2 - Z**2 - L**2) / a**2)
print("PASS four polynomial identities")
