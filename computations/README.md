# Exact computations over Q(φ)

Singular 4.4.1 with `ring r = (0,a),(cx,cy,cz),dp; minpoly = a^2-a-1;`, so `a` is φ and the centre c = (cx, cy, cz) is symbolic. The Python files use exact arithmetic (`fractions`, or sympy where noted).

| File | Purpose |
|---|---|
| `star_audit.py` | Vertices, edges, the I_h group, and an independent audit of the centred stars (from the earlier referee checks) |
| `qphi.py` | Exact Q(√5) arithmetic and the vertex list, for `verify_allcentres.py` |
| `build_d2.py`, `build_dm.py` | Write Singular headers building D₂(c) (72 × 30) and D_m(c) (`python3 build_dm.py m > dm_header_m.sing`) |
| `claimA.sing` | Claim A of the local-formula analysis (exact identity, all 60 vertex–neighbour pairs) |
| `kernel36.sing` → `kernel36.out`, `kernel36_syz.txt.gz` | Kernel module of D₂(c) over K[c]: 27 generators. `M·S = 0` is checked. About 14 min |
| `pick3.sing`, `picked.txt`, `gen1*.sing`, `gen1.txt`, `global_minor*.sing/.txt` | Three independent generators; factorisation of the first; their pivot minor |
| `minor_global.sing`, `minorA*.txt`, `minorA.out`, `check_minorA.sing` | The degree-54 27 × 27 minor of D₂(c): a product of 29 planes |
| `step5_orbit.py` | Intersection over I_h of the interior planes: 53 points, 21 of them interior (needs sympy) |
| `rank_badpoints.sing`, `rank_tests.sing` | rank D₂ = 27 at those 21 points and at test points |
| `equivariant_kernel.py` | No I_h-equivariant kernel formula of degree ≤ 7 |
| `hdr_*.sing`, `perturb.sing` | Perturbing one or two vertices: kernel dimensions 1, 1, 0, 0 |
| `line_kernel.sing`, `line_den.sing`, `d2_line.sing` | The kernel along a line of centres |
| `rank_d3_points.sing` | rank D₃ = 74 at 27 interior centres |
| `rank_d4_pts.*`, `rank_d5_pts.*` | rank D₄ = 129 and rank D₅ = 195 at four centres. These are the values the degree propagation predicts |
| `verify_allcentres.py` | Independent exact re-check of the supplement's lemmas at six centres, with 0–3 exceptional vertices |
| `gale_check.py` | Exact check of NOTE §2a: Σ p_i p′_iᵀ = 0, its localisation, the Gale basis, and the three c-independent stresses (standard library only) |

Generated headers (`d2_header.sing`, `dm_header_*.sing`) are included so that each script runs as is.
