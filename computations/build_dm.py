"""Write a Singular header building D_m(c), the degree-m jump map at centre c.

Columns: edge i<j (order of build_d2.EDGES) times monomials of degree m-2 in X.
Column entry: the jump L_ij^2 * mono, with L_ij(X) = N_ij . X,
N_ij = (p_i - c) x (p_j - c), sign +1 at vertex i, -1 at vertex j.
Rows: vertex v times monomials of degree m in X (Singular's kbase order).
The matrix is left in ring r = (0,a),(cx,cy,cz),dp as matrix M.

Usage: python build_dm.py m > dm_header_m.sing
"""
import sys

from build_d2 import P, EDGES, kstr


def script(m):
    pts = 'list P = ' + ','.join('list(' + ','.join(kstr(t) for t in p) + ')' for p in P) + ';'
    return f'''ring rX = (0,a),(cx,cy,cz,X,Y,Z),(dp(3),dp(3));
minpoly = a^2-a-1;
{pts}
proc crs(list u, list v) {{ return(list(u[2]*v[3]-u[3]*v[2], u[3]*v[1]-u[1]*v[3], u[1]*v[2]-u[2]*v[1])); }}
intmat Ed[{len(EDGES)}][2] = {','.join(f'{i + 1},{j + 1}' for i, j in EDGES)};
// monomials in X,Y,Z of degree m and m-2
ideal rowm, colm; int i1, i2, nm;
for (i1 = {m}; i1 >= 0; i1--) {{ for (i2 = {m} - i1; i2 >= 0; i2--) {{ rowm = rowm, X^i1*Y^i2*Z^({m}-i1-i2); }} }}
rowm = rowm[2..ncols(rowm)];
for (i1 = {m - 2}; i1 >= 0; i1--) {{ for (i2 = {m - 2} - i1; i2 >= 0; i2--) {{ colm = colm, X^i1*Y^i2*Z^({m - 2}-i1-i2); }} }}
colm = colm[2..ncols(colm)];
int nr = ncols(rowm); int nc = ncols(colm);
matrix MX[12*nr][{len(EDGES)}*nc];
int ed, k, t, q, w, iv, jv; list u, v, N; poly L, f; matrix Cf;
list C = cx, cy, cz;
for (ed = 1; ed <= {len(EDGES)}; ed++) {{
  iv = Ed[ed,1]; jv = Ed[ed,2]; u = P[iv]; v = P[jv];
  for (k = 1; k <= 3; k++) {{ u[k] = u[k] - C[k]; v[k] = v[k] - C[k]; }}
  N = crs(u, v); L = N[1]*X + N[2]*Y + N[3]*Z;
  for (q = 1; q <= nc; q++) {{
    f = L^2 * colm[q];
    Cf = coef(f, X*Y*Z);  // row 1: monomials in X,Y,Z; row 2: their coefficients
    for (w = 1; w <= ncols(Cf); w++) {{
      for (t = 1; t <= nr; t++) {{
        if (rowm[t] == Cf[1,w]) {{
          MX[nr*(iv-1)+t, nc*(ed-1)+q] = Cf[2,w];
          MX[nr*(jv-1)+t, nc*(ed-1)+q] = -Cf[2,w];
        }}
      }}
    }}
  }}
}}
ring r = (0,a),(cx,cy,cz),dp;
minpoly = a^2-a-1;
matrix M = imap(rX, MX);
'''


if __name__ == '__main__':
    print(script(int(sys.argv[1])))
