# Centre-independent dimensions of C¹ splines on the icosahedral vertex star

*Mklevns, December 2026. Archived at Zenodo, [doi:10.5281/zenodo.25240992](https://doi.org/10.5281/zenodo.25240992). Draft note, not peer-reviewed. The machine-checked parts are in `lean/`; see "Verification status" for which steps are proved in Lean, which are checked by exact computation, and which are paper arguments.*

## 1. Result

Let P = {p₀, …, p₁₁} be the twelve cyclic permutations of (0, ±1, ±φ), φ = (1 + √5)/2, and I = conv P the regular icosahedron. For c in the interior I°, let Δ_c be the 20 tetrahedra conv(c, face). S¹_d(Δ_c) is the space of C¹ piecewise polynomials of total degree ≤ d on Δ_c, with no boundary conditions.

**Theorem.** For every c ∈ I° and every d ≥ 2,

  dim S¹_d(Δ_c) = 30·C(d+1, 3) − 10·C(d+3, 3) + 36d + 11,

that is 13, 39, 105, 231, … for d = 2, 3, 4, 5. In the jump formulation, rank D₂(c) = 27 and rank D₃(c) = 74 for **every** interior c.

**Corollary.** The same holds for every admissible projective image of the configuration. That is, for g projective with positive denominator on I, cone the faces of g(I) to any interior point. The reason is that spline dimension is invariant under such maps (Billera–Rose homogenization; Whiteley's projective invariance of cofactor spaces).

For comparison: on a *generic* closed tetrahedral vertex star, C¹ splines of degree ≤ 2 are global polynomials, so dim S¹₂ = 10 [DV21, Thm 1.3, after Whiteley]. Here there are **three extra quadratic modes, and they survive every interior displacement of the centre.** Extra splines in special position usually occur on a hypersurface of positions: Morgan–Scott concurrence, points on a conic, coincident face planes. This one occurs on an open set of positions.

## 2. Why the three modes persist

Write v_i = p_i − c and H_i = φ − p_i·c. H_i vanishes exactly when c lies on the plane of the pentagon of neighbours of p_i.

Represent a homogeneous quadratic piece by its vertex gradients g_i. The C¹ conditions become the 30 equations

  g_i · v_j = g_j · v_i  (ij an edge).   (1)

Adjacent vertices satisfy p_i·p_j = φ. So for any b ∈ ℝ³,

  g_i = b + (b·p_i / H_i) p_i  gives  g_i·v_j = b·(p_i + p_j − c) = g_j·v_i.

This produces three independent modes modulo the global quadratics. When H_i = 0, the mode degenerates to the truncated power ½ max(0, p_i·(x − c))². The 20 centres where three pentagon planes meet are exactly the special orbit (φ−1)(±1,±1,±1), (0, ±1, ±(2−φ))-cyclic that appeared in a degree-54 minor computation.

### 2a. A conceptual reason: the conjugate icosahedron is the Gale dual

Let p′_i be the Galois conjugate of p_i (φ ↦ 1 − φ). Since φ(1 − φ) = −1, a coordinate check gives

  Σ_i p_i p′_iᵀ = 0.   (G1)

So the antipodally odd functions on the twelve vertices split orthogonally into {p_i·s} and {p′_i·b}, each of dimension 3. An odd function x satisfies Σ x_i p_i = 0 exactly when x_i = p′_i·b. Taking one vertex from each antipodal pair, the six conjugate vectors are a Gale dual of the six original ones: **the conjugate icosahedron parametrises the linear dependencies of the original.**

Each vertex is adjacent to exactly one vertex of every other antipodal pair. So (G1) localises:

  Σ_{j∼i} p_j p′_jᵀ = −p_i p′_iᵀ.   (G2)

For a skew-symmetric 3 × 3 matrix A, put w_ij = p′_j·A p′_i on the edges. Then w is skew, and (G2) gives Σ_{j∼i} w_ij p_j = −p_i (p′_i·A p′_i) = 0. The row sums vanish too. Indeed Σ_{j∼i} p_j = √5 p_i, so by conjugation Σ_{j∼i} p′_j = −√5 p′_i, and Σ_{j∼i} w_ij = −√5 p′_i·A p′_i = 0. Together,

  Σ_{j∼i} w_ij (p_j − c) = 0  for every c.

These three stresses are independent row dependencies of (1) at **every** centre, because (1) has the row-dependency condition Σ_{j∼i} w_ij v_j = 0. So rank (1) ≤ 27 and dim S¹₂(Δ_c) ≥ 13 for all c at once, without the explicit modes. The upper bound, that there are no further dependencies, is step 2 of §3, which uses the same identity (G2). The identities are checked in exact arithmetic by `computations/gale_check.py`.

## 3. Proof outline

1. **Exceptional set.** The vertices with H_i = 0 lie in a single face. Two of them can't be antipodal, and if p_i·p_j = −φ then the linear functional (p_i + p_j)·x is ≤ 2φ on I and < 2φ at interior points.
2. **Quadratics: rank of (1) is 27.**
   - A row dependency w of (1) reduces, via step 1, to the c-independent system Σ_{j∼i} w_ij p_j = 0.
   - With the Galois-conjugate icosahedron p′ (φ ↦ 1 − φ), the identity (G2) of §2a, Σ_{j∼i} p_j p′_jᵀ = −p_i p′_iᵀ, shows that the solutions are exactly w_ij = p′_j·A p′_i with A skew-symmetric.
   - So there are exactly three dependencies.
3. **Cubics: the 30 edge equations are independent.**
   - Parametrise the cubic pieces by g_i = T(v_i, v_i, ·) and t_f = T_f(v_i, v_j, v_k), 56 unknowns.
   - The C¹ condition across edge ij (faces ijk, ijl) is one scalar equation. Expanding v_l in the basis v_i, v_j, v_k by Cramer's rule gives coefficients det(v_l, v_j, v_k) = μ_e H_i and det(v_i, v_l, v_k) = μ_e H_j, with one constant μ_e = ±2 for both endpoints.
   - A row dependency then gives Σ_j u_ij p_j = 0 at the nine vertices off a face F ⊇ Z. That is M_F u = 0 for a **fixed** 27 × 27 matrix M_F, which does not depend on c. Its determinant is 8 536 064 + 13 811 712 φ ≠ 0.
   - So rank 30, dim of the homogeneous cubic splines = 26, and rank D₃ = 74.
4. **All degrees.** The image of D_m lies in B_m = ker(⊕ J_i → (x,y,z)²), where J_i = (L_ij²) is the square of the ideal of the ray through p_i, and dim B_m = 11·C(m+2,2) − 36. B is generated in degrees 2 and 3, and R₁B₂ ⊆ B₃, so B_m = R_{m−3}B₃ for every m ≥ 3. The image of D is a submodule and rank D₃ = dim B₃ = 74, so the image of D_m contains R_{m−3}B₃ = B_m, and equality holds for all m ≥ 3. Summing gives the formula.

## 4. Verification status

| Step | Status |
|---|---|
| 1. Exceptional-set lemma (`exceptional_set`, `exceptional_support`) | **Lean** |
| 2. Rank 27 of (1) at every interior c (`finrank_solC`) | **Lean** |
| 3. Fixed determinant, all 20 faces (`fixed27_det_ne_zero`) | **Lean** |
| 3. Cramer step and rank 30 of the cubic edge system at every interior c (`cubic_independent`) | **Lean** |
| Identification of homogeneous C¹ splines with systems (1) and (3): dim 𝒮₂ = 9, dim 𝒮₃ = 26 (`finrank_Spl2`, `finrank_Spl3`) | **Lean** |
| Homogeneous decomposition: dim S¹₂ = 13, dim S¹₃ = 39 (`finrank_S1le2`, `finrank_S1le3`) | **Lean** |
| §2a. Identities (G1), (G2), the Gale basis, and three c-independent stresses | Exact computation over ℤ[φ] (`computations/gale_check.py`) |
| 4. Propagation to all degrees | Paper; exact ranks of D₄ (129) and D₅ (195) at four centres agree |
| rank D₂ = 27 in the jump formulation, every interior c | Independent exact proof: a degree-54 minor of D₂ splits into 29 planes, plus an I_h-orbit argument (Singular, `computations/`) |
| rank D₃ = 74 in the jump formulation | Exact at 27 centres, including all special points (Singular) |

The Lean proofs use Lean 4.36.0 and Mathlib, with axioms `propext`, `Classical.choice` and `Quot.sound` only. Finite facts are decided by kernel evaluation over ℤ[φ]. There is no `native_decide` and no `sorry`.

## 5. Literature

- **Reduction to the plane.** A trivariate vertex cone is equivalent to the bivariate C¹₂ problem for the plane complex obtained by projecting from the vertex, including interior vertices with overlapping cells. This is due to Whiteley [W90, §1]. In that language, D₂(c) is the C¹₂ cofactor matrix of the icosahedron graph at the points [p_i − c] ∈ ℝP². System (1) is Kalai's hyperconnectivity matrix of the graph at the vectors v_i [CRS23].
- **Generic behaviour.** Triangulated spheres are generically C¹₂-independent [W90, Prop. 16 and Cor. 17; W96, Thm 10.2.8; NSW21, Prop. 12]. So the three stresses here are a special-position phenomenon.
- **What we did not find.** We found no statement of the icosahedral result, and no example of a special position that is stable on an open set of projection centres, in [W90], [W96], [NSW21], [CJT22], [DV21], [WZD26] or [CRS23]. We would be grateful for pointers.

## 6. Authorship and AI assistance

The author used AI systems throughout.
- The exact computations, the Lean formalisation and these notes were produced with Anthropic's Claude.
- The all-centres argument (`supplement/`) was produced with OpenAI's ChatGPT, then re-checked independently: by separate exact code (`computations/verify_allcentres.py`) and by the Lean files.
- The Gale-duality explanation in §2a was proposed by OpenAI's ChatGPT, in follow-up work on the pentakis dodecahedron: identity (G1), its localisation (G2), and reading the conjugate icosahedron as the Gale dual of the six axes. The observation that the row sums also vanish, which makes the three stresses independent of c, was added while checking it with Claude. All of §2a is verified by `computations/gale_check.py`.
- Every claim above is either machine-checked or labelled as a paper argument. The paper arguments still need expert review.

## References

- [BR91] L. J. Billera, L. L. Rose, A dimension series for multivariate splines, *Discrete Comput. Geom.* 6 (1991) 107–128.
- [CJT22] K. Clinch, B. Jackson, S. Tanigawa, Abstract 3-rigidity and bivariate C¹₂-splines I, *Discrete Analysis* 2022:2.
- [CRS23] L. Crespo Ruiz, F. Santos, Bar-and-joint rigidity on the moment curve coincides with cofactor rigidity on a conic, *Combinatorial Theory* 3(1) (2023) #15.
- [DV21] M. DiPasquale, N. Villamizar, A lower bound for splines on tetrahedral vertex stars, *SIAM J. Appl. Algebra Geom.* (2021), arXiv:2005.13043.
- [NSW21] A. Nixon, B. Schulze, W. Whiteley, Rigidity through a projective lens, *Appl. Sci.* 11 (2021) 11946.
- [W90] W. Whiteley, The geometry of bivariate C¹₂-splines, unpublished draft, 23 Feb 1990.
- [W96] W. Whiteley, Some matroids from discrete applied geometry, *Contemp. Math.* 197 (1996) 171–311.
- [WZD26] Wu, Zheng, Deng, A geometric criterion for the dimension of Morgan–Scott spline spaces, arXiv:2610.21192.
