"""Exact arithmetic in Q(sqrt5) on pairs (a, b) = a + b*sqrt5, and the icosahedron vertices
(cyclic shifts of (0, s, t*phi), s, t in (-1, 1), in the supplement's order)."""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")
from fractions import Fraction as Fr

HALF = Fr(1, 2)


# ---- exact Q(sqrt5) arithmetic on pairs (a, b) = a + b sqrt5 -------------------------
def k(a, b=0):
    return (Fr(a), Fr(b))


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def mul(x, y):
    return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def inv(x):
    n = x[0] * x[0] - 5 * x[1] * x[1]
    assert n != 0
    return (x[0] / n, -x[1] / n)


ZERO, ONE = k(0), k(1)
PHI = (HALF, HALF)


def vertices():
    pts = []
    for a in (-1, 1):
        for b in (-1, 1):
            v = (k(0), k(a), (b * PHI[0], b * PHI[1]))
            pts.extend([v[i:] + v[:i] for i in range(3)])
    return pts
