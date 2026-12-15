"""Independent re-check of the all-centres supplement (Icosahedral-star.md).

Written from the statements in the supplement, using our own Q(sqrt5) arithmetic
(qphi.py), not the supplied check.py.  Checks:

  1. M_F (eq. 5): the fixed 27 x 27 matrix is nonsingular for all 20 faces F,
     exact over Q(sqrt5), plus its determinant for F = (0,1,2).
  2. Gradient system (1) for quadratics, built from the definition: rank 27
     at several centres, including exceptional ones (H_i = 0 for 1, 2, 3 vertices).
  3. Cubic system (56 unknowns), built from the definition via Cramer
     coordinates: rank 30 at the same centres.
  4. The explicit modes g_i = b + (b.p_i / H_i) p_i satisfy (1) and are
     independent modulo global quadratics (rank 3 mod the 6 globals).
  5. Exceptional-set lemma on the sample: Z lies in a face.
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")
import itertools
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qphi import k, add, sub, mul, inv, ZERO, ONE, PHI, HALF, vertices  # noqa: E402

P = vertices()
N = 12


def dot(u, w):
    s = ZERO
    for a, b in zip(u, w):
        s = add(s, mul(a, b))
    return s


def scal(a, u):
    return tuple(mul(a, x) for x in u)


def vsub(u, w):
    return tuple(sub(a, b) for a, b in zip(u, w))


def det3(a, b, c):
    t1 = mul(a[0], sub(mul(b[1], c[2]), mul(b[2], c[1])))
    t2 = mul(a[1], sub(mul(b[0], c[2]), mul(b[2], c[0])))
    t3 = mul(a[2], sub(mul(b[0], c[1]), mul(b[1], c[0])))
    return add(sub(t1, t2), t3)


E = [(i, j) for i, j in itertools.combinations(range(N), 2) if dot(P[i], P[j]) == PHI]
T = [t for t in itertools.combinations(range(N), 3)
     if all(e in E for e in itertools.combinations(t, 2))]
assert len(E) == 30 and len(T) == 20
NB = {i: [j for j in range(N) if (min(i, j), max(i, j)) in E] for i in range(N)}


def rank(rows, ncols):
    A = [list(r) for r in rows]
    rk, col = 0, 0
    for col in range(ncols):
        piv = next((r for r in range(rk, len(A)) if A[r][col] != ZERO), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        iv = inv(A[rk][col])
        for r in range(len(A)):
            if r != rk and A[r][col] != ZERO:
                f = mul(A[r][col], iv)
                A[r] = [sub(a, mul(f, b)) for a, b in zip(A[r], A[rk])]
        rk += 1
    return rk


def det(M):
    A = [list(r) for r in M]
    n, d = len(A), ONE
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != ZERO), None)
        if piv is None:
            return ZERO
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = mul(d, k(-1))
        d = mul(d, A[c][c])
        iv = inv(A[c][c])
        for r in range(c + 1, n):
            if A[r][c] != ZERO:
                f = mul(A[r][c], iv)
                A[r] = [sub(a, mul(f, b)) for a, b in zip(A[r], A[c])]
    return d


# ---- 1. fixed matrix M_F ---------------------------------------------------------------
def MF(F):
    edges = [e for e in E if not (e[0] in F and e[1] in F)]
    rows = []
    for i in range(N):
        if i in F:
            continue
        for a in range(3):
            rows.append([P[e[1]][a] if e[0] == i else P[e[0]][a] if e[1] == i else ZERO
                         for e in edges])
    assert len(rows) == len(edges) == 27
    return rows


dets = [det(MF(F)) for F in T]
assert all(d != ZERO for d in dets)
d0 = dets[T.index((0, 1, 2))]
# report in the (1, phi) basis: a + b sqrt5 = (a - b) + 2b phi
print('1. M_F nonsingular for all 20 faces; det for (0,1,2) in (1,phi) basis:',
      (d0[0] - d0[1], 2 * d0[1]), '; distinct |det| values:', len({d if d[0] > 0 else (-d[0], -d[1]) for d in dets}))


# ---- systems at a centre ---------------------------------------------------------------
def quad_rows(c):
    v = [vsub(p, c) for p in P]
    rows = []
    for i, j in E:   # g_i . v_j - g_j . v_i = 0 ; unknowns g (36)
        r = [ZERO] * 36
        for a in range(3):
            r[3 * i + a] = v[j][a]
            r[3 * j + a] = sub(r[3 * j + a], v[i][a])
        rows.append(r)
    return rows


def coords(basis, w):
    """Cramer: w = sum x_a basis_a."""
    D = det3(*basis)
    out = []
    for a in range(3):
        b = list(basis)
        b[a] = w
        out.append(mul(det3(*b), inv(D)))
    return out


def cubic_rows(c):
    """Unknowns: g_i (36) with T(v_i,v_i,.) . x = g_i . x, and t_f = T_f(v_i,v_j,v_k) (20).
    Edge ij, faces f = ijk, f' = ijl: T_f(v_i, v_j, v_l) = t_{f'}."""
    v = [vsub(p, c) for p in P]
    rows = []
    for i, j in E:
        fs = [t for t in T if i in t and j in t]
        assert len(fs) == 2
        f, f2 = fs
        kk = next(x for x in f if x not in (i, j))
        ll = next(x for x in f2 if x not in (i, j))
        al, be, ga = coords((v[i], v[j], v[kk]), v[ll])
        # T_f(v_i, v_j, v_l) = al*T(v_i,v_j,v_i) + be*T(v_i,v_j,v_j) + ga*t_f
        #                    = al*(g_i . v_j) + be*(g_j . v_i) + ga*t_f
        r = [ZERO] * 56
        for a in range(3):
            r[3 * i + a] = add(r[3 * i + a], mul(al, v[j][a]))
            r[3 * j + a] = add(r[3 * j + a], mul(be, v[i][a]))
        r[36 + T.index(f)] = add(r[36 + T.index(f)], ga)
        r[36 + T.index(f2)] = sub(r[36 + T.index(f2)], ONE)
        rows.append(r)
    return rows


def modes_check(c):
    v = [vsub(p, c) for p in P]
    H = [sub(PHI, dot(p, c)) for p in P]
    if any(h == ZERO for h in H):
        return None
    gens = []
    for b in ((ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE)):
        g = [add_vec(b, scal(mul(dot(b, P[i]), inv(H[i])), P[i])) for i in range(N)]
        for i, j in E:
            assert dot(g[i], v[j]) == dot(g[j], v[i])
        gens.append([x for gi in g for x in gi])
    # global quadratics: g_i = A v_i for symmetric A (6-dim)
    glob = []
    for a, b in [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]:
        A = [[ZERO] * 3 for _ in range(3)]
        A[a][b] = A[b][a] = ONE
        glob.append([x for i in range(N) for x in
                     tuple(dot(A[r], v[i]) for r in range(3))])
    return rank(glob, 36), rank(glob + gens, 36)


def add_vec(u, w):
    return tuple(add(a, b) for a, b in zip(u, w))


q = lambda a, b=0: k(Fr(a), Fr(b))  # noqa: E731
CENTRES = {
    'A (1/7,-2/9,1/11)': (q(Fr(1, 7)), q(Fr(-2, 9)), q(Fr(1, 11))),
    'B (2/5,1/3,-1/4)': (q(Fr(2, 5)), q(Fr(1, 3)), q(Fr(-1, 4))),
    'origin': (ZERO, ZERO, ZERO),
    'triple point (phi-1)(1,1,1)': ((-HALF, HALF),) * 3,
}
# one exceptional plane: c = t * p_0 with p_0 . c = phi  -> t = phi / R^2
R2 = dot(P[0], P[0])
CENTRES['on 1 pentagon plane (phi/R^2) p_0'] = scal(mul(PHI, inv(R2)), P[0])
# two exceptional planes: midpoint direction of edge (0,j): c = s (p_0 + p_j), s chosen so p_0.c = phi
j0 = NB[0][0]
m = add_vec(P[0], P[j0])
CENTRES[f'on 2 pentagon planes (p_0, p_{j0})'] = scal(mul(PHI, inv(dot(P[0], m))), m)


def interior(c):
    # inside iff every face plane has c strictly on the same side as the origin: n_f . x < n_f . p_i
    for f in T:
        a, b, cc = (P[x] for x in f)
        nrm = (sub(mul(vsub(b, a)[1], vsub(cc, a)[2]), mul(vsub(b, a)[2], vsub(cc, a)[1])),
               sub(mul(vsub(b, a)[2], vsub(cc, a)[0]), mul(vsub(b, a)[0], vsub(cc, a)[2])),
               sub(mul(vsub(b, a)[0], vsub(cc, a)[1]), mul(vsub(b, a)[1], vsub(cc, a)[0])))
        s0 = dot(nrm, vsub(ZERO3, a))
        s1 = dot(nrm, vsub(c, a))
        if not (sign(s0) == sign(s1) != 0):
            return False
    return True


ZERO3 = (ZERO, ZERO, ZERO)


def sign(x):
    a, b = x  # a + b sqrt5
    if b == 0:
        return (a > 0) - (a < 0)
    if a == 0:
        return (b > 0) - (b < 0)
    if (a > 0) == (b > 0):
        return 1 if a > 0 else -1
    # opposite signs: compare a^2 with 5 b^2
    big = a * a - 5 * b * b
    return (1 if a > 0 else -1) * ((big > 0) - (big < 0))


for name, c in CENTRES.items():
    H = [sub(PHI, dot(p, c)) for p in P]
    Z = [i for i in range(N) if H[i] == ZERO]
    assert interior(c), name
    assert any(set(Z) <= set(f) for f in T)
    rq = rank(quad_rows(c), 36)
    rc = rank(cubic_rows(c), 56)
    mc = modes_check(c)
    print(f'{name:38s} Z={Z}  rank(1)={rq}  rank(cubic)={rc}  modes(glob,glob+3)={mc}')
    assert rq == 27 and rc == 30
print('all checks passed')
