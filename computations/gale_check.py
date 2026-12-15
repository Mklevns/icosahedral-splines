"""Exact check of the Gale-duality identities in NOTE.md, section 2a.

Numbers are pairs (a, b) meaning a + b*phi, with phi^2 = phi + 1. Standard library only.
Every check raises an error on failure (no assert statements), so it also holds under python -O.
Run: python3 gale_check.py
"""
from itertools import combinations, product

ZERO, ONE, PHI = (0, 0), (1, 0), (0, 1)
SQRT5 = (-1, 2)  # 2*phi - 1


def require(ok, what):
    if not ok:
        raise SystemExit("FAILED: " + what)


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def neg(x):
    return (-x[0], -x[1])


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c + b * d, a * d + b * c + b * d)


def total(xs):
    s = ZERO
    for x in xs:
        s = add(s, x)
    return s


def conj(x):  # phi -> 1 - phi
    return (x[0] + x[1], -x[1])


def dot(u, v):
    return total(mul(a, b) for a, b in zip(u, v))


def det3(m):
    (a, b, c), (d, e, f), (g, h, i) = m
    return total([mul(a, add(mul(e, i), neg(mul(f, h)))),
                  neg(mul(b, add(mul(d, i), neg(mul(f, g))))),
                  mul(c, add(mul(d, h), neg(mul(e, g))))])


# The twelve vertices: cyclic shifts of (0, +-1, +-phi), and their conjugates p'.
P = []
for s1, s2 in product((1, -1), repeat=2):
    v = (ZERO, (s1, 0), (0, s2))
    P += [v[k:] + v[:k] for k in range(3)]
Pc = [tuple(conj(t) for t in p) for p in P]
n = 12
nbrs = {i: [j for j in range(n) if j != i and dot(P[i], P[j]) == PHI] for i in range(n)}
require(all(len(nbrs[i]) == 5 for i in range(n)), "icosahedron graph")
anti = {i: next(j for j in range(n) if P[j] == tuple(neg(t) for t in P[i])) for i in range(n)}

# (G1) sum_i p_i p'_i^T = 0
require(all(total(mul(P[i][a], Pc[i][b]) for i in range(n)) == ZERO
            for a in range(3) for b in range(3)), "(G1) global identity")

# Each vertex is adjacent to exactly one vertex of every other antipodal pair.
for i in range(n):
    pairs = {frozenset((j, anti[j])) for j in nbrs[i]}
    require(len(pairs) == 5 and frozenset((i, anti[i])) not in pairs, "one neighbour per antipodal pair")

# (G2) sum_{j~i} p_j p'_j^T = -p_i p'_i^T
require(all(total(mul(P[j][a], Pc[j][b]) for j in nbrs[i]) == neg(mul(P[i][a], Pc[i][b]))
            for i in range(n) for a in range(3) for b in range(3)), "(G2) local identity")

# Neighbour sums: sum_{j~i} p_j = sqrt5 p_i and sum_{j~i} p'_j = -sqrt5 p'_i
require(all(total(P[j][a] for j in nbrs[i]) == mul(SQRT5, P[i][a]) for i in range(n) for a in range(3)),
        "neighbour sum of p")
require(all(total(Pc[j][a] for j in nbrs[i]) == neg(mul(SQRT5, Pc[i][a])) for i in range(n) for a in range(3)),
        "neighbour sum of p'")

# Gale duality on one representative per antipodal pair: [p_i | p'_i] is a nonsingular 6 x 6 matrix,
# and the two 3-column blocks are orthogonal by (G1), so odd x has sum x_i p_i = 0 iff x_i = p'_i . b.
reps = [i for i in range(n) if i < anti[i]]
require(len(reps) == 6, "representatives")


def det(m):  # exact determinant over Q(phi) by expansion (6 x 6 is small)
    if len(m) == 1:
        return m[0][0]
    s = ZERO
    for k in range(len(m)):
        minor = [row[:k] + row[k + 1:] for row in m[1:]]
        term = mul(m[0][k], det(minor))
        s = add(s, term if k % 2 == 0 else neg(term))
    return s


require(det([list(P[i]) + list(Pc[i]) for i in reps]) != ZERO, "Gale pair is a basis")

# The three stresses w_ij = p'_j . A p'_i (A skew): skew, sum_j w_ij p_j = 0, sum_j w_ij = 0.
basis = []
for a, b in [(0, 1), (0, 2), (1, 2)]:
    A = [[ZERO] * 3 for _ in range(3)]
    A[a][b], A[b][a] = ONE, neg(ONE)
    basis.append(A)


def w(A, i, j):
    return total(mul(mul(Pc[j][x], A[x][y]), Pc[i][y]) for x in range(3) for y in range(3))


edges = sorted((i, j) for i in range(n) for j in nbrs[i] if i < j)
for A in basis:
    for i in range(n):
        require(all(w(A, i, j) == neg(w(A, j, i)) for j in nbrs[i]), "skew")
        require(all(total(mul(w(A, i, j), P[j][k]) for j in nbrs[i]) == ZERO for k in range(3)),
                "sum_j w_ij p_j = 0")
        require(total(w(A, i, j) for j in nbrs[i]) == ZERO, "sum_j w_ij = 0")
vecs = [[w(A, i, j) for i, j in edges] for A in basis]
require(any(det3([[v[e] for e in es] for v in vecs]) != ZERO for es in combinations(range(len(edges)), 3)),
        "the three stresses are independent")

print("(G1), (G2), neighbour sums, Gale basis and three c-independent stresses: all exact checks passed")
