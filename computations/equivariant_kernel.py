"""Exact closed form for the quadratic modes at a symbolic centre c, by an
I_h-equivariant ansatz.  Writes a Singular script; run it with Singular.

Write the modes as q(c) = K(c) a with K a 30 x 3 polynomial matrix in c and a in
K^3 (natural representation).  Equivariance (README Section 2, extended to a
moving centre): for g in I_h sending edge e to edge g e,

    K_{g e}(g c) = sigma(g, e) det(g) K_e(c) g^{-1},

with sigma = +1 if g preserves the i<j orientation of the edge and -1 if not.
I_h is transitive on edges, so the single row K_{e0}, e0 = (0, 1), determines K.
It must be invariant under the stabilizer of e0 (order 4).  All vertices are
equivalent, so D_2(c) K(c) = 0 reduces to the 6 x 3 polynomial equations at
vertex 0.  The unknown coefficients of K_{e0} (degree <= d) are ring variables;
their equations are linear.

Usage: python equivariant_kernel.py d > eqk_d.sing; Singular -q eqk_d.sing
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")
import sys
from itertools import combinations
from math import comb

from build_d2 import P, EDGES, kstr, K
from star_audit import orthogonal_group, det


def mat_of(b, B):
    # g with g b_k = B_k, i.e. g = [B][b]^{-1}; returned as rows of K.
    Bm = [[B[k][r] for k in range(3)] for r in range(3)]  # columns B_k
    bm = [[b[k][r] for k in range(3)] for r in range(3)]
    inv = inverse3(bm)
    return [[sum((Bm[r][k] * inv[k][s] for k in range(3)), K(0)) for s in range(3)] for r in range(3)]


def inverse3(m):
    d = det(*[tuple(m[r]) for r in range(3)])
    di = d.inv()
    cof = [[(m[(r + 1) % 3][(s + 1) % 3] * m[(r + 2) % 3][(s + 2) % 3]
             - m[(r + 1) % 3][(s + 2) % 3] * m[(r + 2) % 3][(s + 1) % 3]) for s in range(3)] for r in range(3)]
    return [[cof[s][r] * di for s in range(3)] for r in range(3)]


def group():
    out = []
    for perm, tr, sign, b, B in orthogonal_group(P):
        g = mat_of(b, B)
        out.append((perm, g, sign))
    assert len(out) == 120
    return out


def transpose(g):
    return [[g[s][r] for s in range(3)] for r in range(3)]


def sing_matrix(name, g):
    return f'matrix {name}[3][3] = ' + ','.join(kstr(g[r][s]) for r in range(3) for s in range(3)) + ';'


def script(d):
    G = group()
    e0 = (0, 1)
    nmon = comb(d + 3, 3)
    nu = 3 * nmon
    lines = [f'// equivariant ansatz, degree <= {d}, {nu} unknowns',
             f'ring r = (0,a),(cx,cy,cz,u(1..{nu})),dp;',
             'minpoly = a^2-a-1;',
             'option(redSB); option(redTail);',
             'list P = ' + ','.join('list(' + ','.join(kstr(t) for t in p) + ')' for p in P) + ';',
             'proc crs(list u, list v) { return(list(u[2]*v[3]-u[3]*v[2], u[3]*v[1]-u[1]*v[3], u[1]*v[2]-u[2]*v[1])); }',
             f'ideal mon = maxideal(0); int dd; for (dd = 1; dd <= {d}; dd++) {{ mon = mon, maxideal(dd); }}',
             ]
    # maxideal uses all ring variables; build c-monomials explicitly instead.
    lines[-1] = ('ideal mon = 1; int dd, ii, jj, kk; '
                 f'for (dd = 1; dd <= {d}; dd++) {{ for (ii = dd; ii >= 0; ii--) {{ for (jj = dd - ii; jj >= 0; jj--) '
                 '{ kk = dd - ii - jj; mon = mon, cx^ii*cy^jj*cz^kk; } } }')
    lines += [
        f'if (ncols(mon) != {nmon}) {{ "monomial count wrong"; quit; }}',
        'matrix K0[1][3]; int m, col;',
        'for (col = 1; col <= 3; col++) { for (m = 1; m <= ncols(mon); m++) '
        f'{{ K0[1,col] = K0[1,col] + u((col-1)*{nmon}+m)*mon[m]; }} }}',
        # rowimg(g): row for edge g e0, as a function of c: sigma det(g) K0(g^{-1} c) g^{-1}
        'proc rowimg(matrix g, int sg) {',
        '  matrix gi = transpose(g);',  # orthogonal
        '  ideal im = maxideal(1);',  # identity on the unknowns u
        '  im[1] = gi[1,1]*cx+gi[1,2]*cy+gi[1,3]*cz; im[2] = gi[2,1]*cx+gi[2,2]*cy+gi[2,3]*cz; im[3] = gi[3,1]*cx+gi[3,2]*cy+gi[3,3]*cz;',
        '  map f = basering, im;',
        '  matrix R = f(K0);',
        '  return(sg * R * gi);',
        '}',
        'ideal E;',
    ]
    # stabilizer constraints and the five edges at vertex 0
    stab = []
    rep = {}
    for perm, g, sgn in G:
        img = (perm[e0[0]], perm[e0[1]])
        e = tuple(sorted(img))
        sigma = 1 if img[0] < img[1] else -1
        if e == e0:
            stab.append((g, sigma * sgn))
        if 0 in e and e not in rep:
            rep[e] = (g, sigma * sgn)
    assert len(stab) == 4 and len(rep) == 5
    for k, (g, s) in enumerate(stab):
        lines.append(sing_matrix(f'H{k}', g))
        lines.append(f'E = E, ideal(rowimg(H{k}, {s}) - K0);')
    lines.append('list Rows;')
    nbrs = sorted(rep)
    for k, e in enumerate(nbrs):
        g, s = rep[e]
        lines.append(sing_matrix(f'G{k}', g))
        lines.append(f'Rows[{k + 1}] = rowimg(G{k}, {s});')
    lines.append('intvec nb = ' + ','.join(str(e[1] + 1) for e in nbrs) + ';')
    lines += [
        'list C = cx,cy,cz; list u0, v0, N; ideal Qc; matrix V[6][3]; int k, t;',
        'for (k = 1; k <= 5; k++) {',
        '  u0 = P[1]; v0 = P[nb[k]];',
        '  for (t = 1; t <= 3; t++) { u0[t] = u0[t] - C[t]; v0[t] = v0[t] - C[t]; }',
        '  N = crs(u0, v0);',
        '  Qc = N[1]^2, 2*N[1]*N[2], 2*N[1]*N[3], N[2]^2, 2*N[2]*N[3], N[3]^2;',
        '  for (t = 1; t <= 6; t++) { for (col = 1; col <= 3; col++) { V[t,col] = V[t,col] + Qc[t]*Rows[k][1,col]; } }',
        '}',  # vertex 0 is the smaller endpoint of every edge at it: sign +1
        'E = E, ideal(V);',
        # split each equation into its c-coefficients (linear forms in u)
        'ideal L; int q; matrix Cf;',
        'for (q = 1; q <= ncols(E); q++) { if (E[q] != 0) { Cf = coef(E[q], cx*cy*cz); for (t = 1; t <= ncols(Cf); t++) { L = L, Cf[2,t]; } } }',
        'L = std(L);',
        f'"unknowns:", {nu}, "independent equations:", size(L), "solution dim:", {nu} - size(L);',
        'matrix Ks = reduce(K0, L);',
        'write(":w eqk_' + str(d) + '_row.txt", Ks);',
        'quit;',
    ]
    return '\n'.join(lines) + '\n'


if __name__ == '__main__':
    print(script(int(sys.argv[1])))
