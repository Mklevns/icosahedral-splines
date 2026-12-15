"""Write the Singular script for D_2(c), the degree-two jump map of the
icosahedral vertex star with centre c = (cx, cy, cz) symbolic.

Vertex order and edge orientation match star_audit.py (from the earlier referee checks):
p_k are the cyclic shifts of (0, s, t*phi), s, t in {-1, 1}; index 9 is -p_0.
Column for edge i<j: the jump L_ij^2 with L_ij(X) = N_ij . X and
N_ij = (p_i - c) x (p_j - c), entered with sign +1 at vertex i and -1 at j.
Rows: 6 quadratic monomials X^2, XY, XZ, Y^2, YZ, Z^2 for each of the 12 vertices (72 rows).
The field is Q(a) with a^2 = a + 1, so a = phi and sqrt(5) = 2a - 1.
"""
import sys
from itertools import product, combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from star_audit import star, K  # noqa: E402

P, T, E = star('I')
EDGES = sorted(E)  # i < j


def kstr(x):
    x = x if isinstance(x, K) else K(x)
    return f'({x.a}+({x.b})*a)'


def points_singular():
    return ['list(' + ','.join(kstr(t) for t in p) + ')' for p in P]


def script(out_matrix='D2.txt'):
    pts = points_singular()
    lines = [
        'ring r = (0,a),(cx,cy,cz),dp;',
        'minpoly = a^2-a-1;',
        'option(redSB);',
        'list P = ' + ','.join(f'list({p[5:-1]})' for p in pts) + ';',
        'list C = cx,cy,cz;',
        'proc crs(list u, list v) { return(list(u[2]*v[3]-u[3]*v[2], u[3]*v[1]-u[1]*v[3], u[1]*v[2]-u[2]*v[1])); }',
    ]
    lines += [
        'int ne = %d;' % len(EDGES),
        'intmat Ed[%d][2] = %s;' % (len(EDGES), ','.join(f'{i + 1},{j + 1}' for i, j in EDGES)),
        'matrix M[72][ne];',
        'int e, k, i, j; list u, v, N; ideal Qc;',
        'for (e = 1; e <= ne; e++) {',
        '  i = Ed[e,1]; j = Ed[e,2];',
        '  u = P[i]; v = P[j];',
        '  for (k = 1; k <= 3; k++) { u[k] = u[k] - C[k]; v[k] = v[k] - C[k]; }',
        '  N = crs(u, v);',
        '  // coefficients of (N.X)^2 on X^2, XY, XZ, Y^2, YZ, Z^2',
        '  Qc = N[1]^2, 2*N[1]*N[2], 2*N[1]*N[3], N[2]^2, 2*N[2]*N[3], N[3]^2;',
        '  for (k = 1; k <= 6; k++) { M[6*(i-1)+k, e] = Qc[k]; M[6*(j-1)+k, e] = -Qc[k]; }',
        '}',
    ]
    return '\n'.join(lines) + '\n'


if __name__ == '__main__':
    print(script())
    print('// edges (0-based):', EDGES, file=sys.stderr)
