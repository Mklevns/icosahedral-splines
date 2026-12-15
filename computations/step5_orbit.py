"""Step 5: rank D_2(c) = 27 for every c in the open interior of the icosahedron.

Input: minorA_factors.txt, the factorisation (Singular) of one 27 x 27 minor
of D_2(c) (rows/columns in minor_global.sing). It is a product of planes.

Argument.  For g in I_h, (P, g c) is the image of (P, c) under the orthogonal
map g, which permutes P; so dim S^1_2 and rank D_2 agree at c and g c.  Hence
rank D_2(c) = 27 unless minor_A(g c) = 0 for all g, i.e. unless the whole orbit
of c lies on the zero set Z of minor_A.  Planes of Z missing the open interior
can be dropped.  The bad set inside the interior is therefore contained in

    B = intersection over g of g^{-1}(union of interior-cutting planes of Z),

computed here exactly over Q(phi) as a finite union of affine subspaces.
Every component of B that meets the open interior is reported; points are
then checked directly (rank_tests).  All arithmetic is exact.
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")
import re
from fractions import Fraction as Q
from itertools import product

from build_d2 import P, K
from star_audit import star
from equivariant_kernel import group

_, T, _ = star('I')
phi = K(0, 1)


# ---- parse the Singular factor list -------------------------------------------------
def parse_planes(path='minorA_factors.txt'):
    txt = open(path).read()
    # Singular writes list entries separated by commas/newlines; extract linear
    # polynomials in cx, cy, cz with coefficients in Q(a).
    items = [s.strip() for s in re.split(r',(?![^()]*\))', txt.replace('\n', ''))]
    planes = []
    for s in items:
        if not re.search(r'c[xyz]', s):
            continue
        planes.append(linear(s))
    return planes


class Lin:
    """n . c + d with n in K^3, d in K."""
    def __init__(self, n=(0, 0, 0), d=0):
        self.n = tuple(x if isinstance(x, K) else K(x) for x in n)
        self.d = d if isinstance(d, K) else K(d)

    def __add__(self, o):
        o = o if isinstance(o, Lin) else Lin(d=o)
        return Lin(tuple(x + y for x, y in zip(self.n, o.n)), self.d + o.d)
    __radd__ = __add__

    def __neg__(self):
        return Lin(tuple(-x for x in self.n), -self.d)

    def __sub__(self, o):
        return self + (-o if isinstance(o, Lin) else Lin(d=-o if not isinstance(o, K) else -o))

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, s):
        assert not isinstance(s, Lin), 'nonlinear factor'
        return Lin(tuple(x * s for x in self.n), self.d * s)
    __rmul__ = __mul__


def linear(s):
    import sympy as sp
    cx, cy, cz, a = sp.symbols('cx cy cz a')
    e = sp.expand(sp.sympify(s.replace('^', '**'), locals={'cx': cx, 'cy': cy, 'cz': cz, 'a': a}))
    poly = sp.Poly(e, cx, cy, cz)
    assert poly.total_degree() == 1, s

    def tok(expr):
        pa = sp.Poly(sp.expand(expr), a)
        assert pa.degree() <= 1
        c0 = pa.coeff_monomial(1)
        c1 = pa.coeff_monomial(a) if pa.degree() == 1 else 0
        return K(Q(int(sp.numer(c0)), int(sp.denom(c0))), Q(int(sp.numer(c1)), int(sp.denom(c1))))
    n = tuple(tok(poly.coeff_monomial(m)) for m in (cx, cy, cz))
    d = tok(poly.coeff_monomial(1))
    return (n, d)


def dotk(u, v):
    return sum((x * y for x, y in zip(u, v)), K(0))


def sign(x):
    # sign of a + b phi in the real embedding phi = 1.618..., exactly
    a, b = x.a, x.b
    if b == 0:
        return (a > 0) - (a < 0)
    # a + b phi > 0  <=>  b phi > -a
    t = Q(-a, 1) / b  # phi > t if b > 0, phi < t if b < 0
    gt = phi_gt(t)
    return (1 if gt else -1) if b > 0 else (-1 if gt else 1)


def phi_gt(t):
    # phi > t exactly: phi = (1 + sqrt5)/2 > t  <=>  sqrt5 > 2t - 1
    s = 2 * t - 1
    return s < 0 or 5 > s * s


def cuts_interior(pl):
    n, d = pl
    vals = [sign(dotk(n, p) + d) for p in P]
    return min(vals) < 0 < max(vals)


# ---- exact affine subspaces ---------------------------------------------------------
def rref(rows):
    """rows: list of (n0, n1, n2, d) meaning n.c + d = 0.  Returns reduced rows or None if empty."""
    M = [list(r) for r in rows]
    piv = []
    r = 0
    for col in range(3):
        k = next((i for i in range(r, len(M)) if M[i][col]), None)
        if k is None:
            continue
        M[r], M[k] = M[k], M[r]
        inv = M[r][col].inv()
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][col]:
                f = M[i][col]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(col)
        r += 1
    for row in M[r:]:
        if row[3]:
            return None  # inconsistent: 0 = nonzero
    return tuple(tuple(row) for row in M[:r])


def key(sub):
    return tuple((x.a, x.b) for row in sub for x in row)


def intersect(sub, plane):
    n, d = plane
    return rref(list(sub) + [(*n, d)])


def contains(big, small):
    # small subset of big  <=>  adding big's equations to small changes nothing
    return all(intersect(small, (row[:3], row[3])) == small for row in big)


def main():
    planes = parse_planes()
    cut = [p for p in planes if cuts_interior(p)]
    print(f'{len(planes)} distinct planes in minor_A, {len(cut)} cut the open interior')
    G = group()
    # g^{-1} plane: {c : n.(g c) + d = 0} = {(g^T n).c + d = 0}
    def pull(g, pl):
        n, d = pl
        return (tuple(dotk([g[r][s] for r in range(3)], n) for s in range(3)), d)

    comps = {key(rref([(*p[0], p[1])])): rref([(*p[0], p[1])]) for p in cut}
    for gi, (perm, g, sg) in enumerate(G):
        new = {}
        gp = [pull(g, p) for p in cut]
        for sub in comps.values():
            for pl in gp:
                s = intersect(sub, pl)
                if s is not None:
                    new[key(s)] = s
        # drop components contained in others
        items = list(new.values())
        keep = [s for s in items if not any(t is not s and len(t) < len(s) and contains(t, s) for t in items)]
        comps = {key(s): s for s in keep}
    print('components of the bad set B (affine subspaces):')
    for s in comps.values():
        dim = 3 - len(s)
        if dim == 0:
            pt = tuple(-row[3] for row in s)
            inside = all(sign(f) < 0 for f in face_values(pt))
            print(f'  point {pt}  strictly inside: {inside}')
        else:
            print(f'  dimension {dim}: equations {s}')
    return comps


def face_values(pt):
    # for each face plane n.x = h (outward), return n.pt - h; interior iff all < 0
    out = []
    for t in T:
        a, b, c = (P[i] for i in t)
        u = [b[k] - a[k] for k in range(3)]
        v = [c[k] - a[k] for k in range(3)]
        n = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]
        h = dotk(n, a)
        if sign(h) < 0:
            n = [-x for x in n]
            h = -h
        out.append(dotk(n, pt) - h)
    return out


if __name__ == '__main__':
    main()
