#!/usr/bin/env python3
"""Independent integer tests for the quadratic obstruction in the paper.

Only Python's standard library is needed. No floating-point ranks or angles.
"""
from itertools import combinations
from math import comb
from random import Random


def require(test, label):
    if not test:
        raise ValueError(label)


def symmetric(d, mask, lift=None):
    a = [[0] * d for _ in range(d)]
    for k, (i, j) in enumerate(combinations(range(d), 2)):
        a[i][j] = a[j][i] = (mask >> k) & 1
    if lift is not None:
        for i in range(d):
            for j in range(i + 1):
                a[i][j] += 2 * lift.randint(-6, 6)
                a[j][i] = a[i][j]
    return a


def alternating(d, pairs):
    a = symmetric(d, 0)
    for k in range(pairs):
        a[2*k][2*k+1] = a[2*k+1][2*k] = 1
    return a


def trace_polynomial(c, g):
    d = len(c)
    cg = [[sum(x*y for x, y in zip(row, col)) for col in g] for row in c]
    t = sum(cg[i][i] for i in range(d))
    u = sum(cg[i][j] * cg[j][i] for i in range(d) for j in range(d))
    z = 2*u + t*t
    require(z % 8 == 0, "non-integral trace polynomial")
    return z // 8

def block_polynomial(c, pairs):
    k = sum(c[2*i][2*i+1] % 2 for i in range(pairs))
    total = k*(k+1)//2
    for i, j in combinations(range(pairs), 2):
        a, b = 2*i, 2*j
        total += c[a][b]*c[a+1][b+1] + c[a+1][b]*c[a][b+1]
    return total % 2


def polar_polynomial(c, g):
    edges = [(i, j) for i, j in combinations(range(len(c)), 2) if c[i][j] % 2]
    total = sum(g[i][j] for i, j in edges)
    for (i, j), (k, l) in combinations(edges, 2):
        total += g[i][k]*g[j][l] + g[i][l]*g[j][k] + g[i][j]*g[k][l]
    return total % 2


def matrices():
    count = 0
    rng = Random(503)
    for d in range(1, 5):
        for a in range(1 << comb(d, 2)):
            for b in range(1 << comb(d, 2)):
                c, g = symmetric(d, a), symmetric(d, b)
                target = polar_polynomial(c, g)
                require(trace_polynomial(c, g) % 2 == target, "binary coefficients")
                lifted = trace_polynomial(symmetric(d, a, rng), symmetric(d, b, rng))
                require(lifted % 2 == target, "simultaneous lift")
                count += 1
    print(count, "ordered pairs of alternating matrices and as many lifts")
    count = 0
    for d in range(1, 7):
        for m in range(1 + d//2):
            s = 0
            g = alternating(d, m)
            for a in range(1 << comb(d, 2)):
                c = symmetric(d, a)
                r = trace_polynomial(c, g) % 2
                require(r == block_polynomial(c, m), "block expression")
                s += 1 - 2*r
                count += 1
            multiplicity = 2 ** (comb(d, 2) - comb(2*m, 2))
            require(s == multiplicity * 4**comb(m, 2) * real_power(m+1), "sum")
    print(count, "symplectic-block tests including zero blocks")


def real_power(n):
    a, b = 1, 0
    for _ in range(n):
        a, b = a-b, a+b
    return a


def compare(d, val, sign=-1, shift=2, k=4, factor=4):
    b = d*(d+1)//2
    n, m = b+shift, (d-1)//2
    require(d % 4 == 1 and 25 <= d <= 45, "range")
    require(val == b+1, "value")
    require(n-1-2*d == comb(d-1, 2), "rank")
    require(n > 2*d+3 and (2*k-1)**2 * (n-1-d) > (d+1)*(n-1), "relative")
    left = sum(comb(n, 2*j)*(-1)**j for j in range(1+n//2))
    internal = sum(comb(m, j)*(-1)**(j*(j+1)//2) for j in range(m+1))
    require(left == real_power(n) and left, "even words")
    require(internal == real_power(m+1) and internal, "internal entries")
    require(left == sign * 2**d * factor**comb(m, 2) * internal, "opposite")
    return n


def controls():
    bad = [("value", (25, 325), {}), ("range", (27, 379), {}),
           ("rank", (25, 326), {"shift": 1}),
           ("relative", (45, 1036), {"k": 3}),
           ("opposite", (25, 326), {"sign": 1}),
           ("opposite", (29, 436), {"factor": 2})]
    for label, args, kw in bad:
        try:
            compare(*args, **kw)
        except ValueError as exc:
            require(str(exc) == label, "control failed for wrong reason")
        else:
            raise ValueError(f"accepted altered input {label}")
    print(len(bad), "negative controls rejected for the intended reason")


if __name__ == "__main__":
    matrices()
    for d, val in [(25, 326), (29, 436), (33, 562), (37, 704), (41, 862), (45, 1036)]:
        print("dimension", d, "value", val, "excluded order", compare(d, val))
    controls()
