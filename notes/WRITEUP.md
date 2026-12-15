# Quadratic C¹ splines on the icosahedral vertex star with a displaced centre

Draft, 14 Dec 2026. Internal write-up (plan step 6). It makes no priority claim; the literature check (step 8) comes before any outside use. Computations are exact over K = Q(φ), φ² = φ + 1, in Singular 4.4.1 and in Python with exact Q(φ) arithmetic. Scripts are in this folder; `RESULTS.md` maps each claim to its script.

## 1. Setting

Let P = {p₀, …, p₁₁} be the cyclic permutations of (0, ±1, ±φ), in the order of `computations/star_audit.py` (so p₉ = −p₀). Their convex hull I is a regular icosahedron with 20 triangular faces, and R² = |pᵢ|² = 2 + φ. For c in the open interior I°, let Δ_c be the tetrahedral partition of I into the 20 cones from c over the faces. Δ₀ is the star of the earlier referee supplement (`R-centred-star.md`, cited below as [R]). S¹_d(Δ_c) is the space of C¹ piecewise polynomials of degree ≤ d on Δ_c.

**Jump model** ([R] §1, unchanged for any c ∈ I°). Edge ij of the link gives the interior face through c, pᵢ, pⱼ, with normal Nᵢⱼ(c) = (pᵢ − c) × (pⱼ − c) = pᵢ × pⱼ + c × (pᵢ − pⱼ). Every entry of Nᵢⱼ(c) has degree ≤ 1 in c. A homogeneous jump of degree m about c is (Nᵢⱼ·X)² qᵢⱼ with qᵢⱼ ∈ R_{m−2}, X = x − c. D_m(c) is the signed incidence map whose vertex-i component is Σ_{j∼i} ±(Nᵢⱼ·X)² qᵢⱼ. Then

  dim S¹_d(Δ_c) = C(d+3, 3) + Σ_{m=2}^{d} dim ker D_m(c).

D₂(c) is a 72 × 30 matrix and D₃(c) a 120 × 90 matrix; their entries are polynomials of degree ≤ 2 in c (`build_d2.py`, `build_dm.py`).

## 2. Projective invariance

**Lemma 1.** Let g(x) = (Ax + b)/h(x), with h(x) = ℓ·x + δ, be a projective map whose matrix M = [[A, b], [ℓᵀ, δ]] is invertible and with h > 0 on a convex polytope containing the tetrahedral partition Δ. Then gΔ is a tetrahedral partition, and dim S^r_d(gΔ) = dim S^r_d(Δ) for all r and d.

*Proof.* Where h > 0, g is a diffeomorphism that maps segments to segments, so it maps the tetrahedra, faces and incidences of Δ to those of gΔ. For a spline s on gΔ, put (Φs)(x) = h(x)^d · s(g(x)). On each tetrahedron, s is a polynomial p of degree ≤ d, and h^d · p((Ax+b)/h) is a polynomial of degree ≤ d (homogenisation). C^r smoothness is kept because s ∘ g is C^r wherever g is a diffeomorphism, and h^d is smooth. Let (ℓ′, δ′) be the last row of M⁻¹. Applying it to M(x, 1)ᵀ = h(x)(g(x), 1)ᵀ gives h(x)·(ℓ′·g(x) + δ′) = 1. So the inverse map g⁻¹ has denominator h′ = 1/(h ∘ g⁻¹) > 0 on gΔ, and Φ⁻¹t = h′^d · (t ∘ g⁻¹) is the inverse of Φ. Φ is linear and bijective, and maps global polynomials to global polynomials. ∎

*Remark (literature, step 8).* Lemma 1 is classical. It is the Billera–Rose homogenization S^r_d(Δ) ≅ S^r(Δ̂)_d [BR91], combined with the fact that an admissible projective map is a linear map of R⁴ that preserves the cone. For C¹₂ cofactors it is Whiteley's projective invariance [W96, Thm 11.3.2]. See `LITERATURE.md` §1a.

In particular, Δ(gP, g c) and Δ(P, c) have equal spline dimensions in every degree whenever h > 0 on I. If that positivity fails, g sends some point across the plane at infinity, rays flip and the fan changes; this is the domain condition in the local-formula note.

## 3. Main result in degree 2

**Theorem A.** For every c ∈ I°, rank D₂(c) = 27. Hence dim ker D₂(c) = 3 and dim S¹₂(Δ_c) = 10 + 3 = 13.

*Proof.* Upper bound: the rank of a polynomial matrix at a point is at most its rank over the field K(c). Here that rank is 27, because ker D₂ has rank 3 over K(c) (§4). So all 28 × 28 minors vanish identically, and rank D₂(c) ≤ 27 for every c. Lower bound:

1. Let Δ_A(c) be the 27 × 27 minor of D₂(c) with rows (1, 7, 13, 19, 25, 31, 37, 43, 49, 55, 61, 2, 8, 14, 20, 26, 32, 38, 44, 50, 56, 4, 10, 16, 22, 28, 34) and edge columns 1, 14, 30 removed. Exactly, Δ_A = κ ∏_k Π_k(c)^{m_k}: 29 distinct planes Π_k over K, of total degree 54 (`minor_global.sing`). `check_minorA.sing` re-checks the product, and agreement with direct determinants at three rational centres.
2. A plane meets I° exactly when the 12 vertices lie strictly on both sides of it; this is an exact sign test in Q(φ). Twelve of the 29 planes meet I°; let Z be their union. The others are face planes, or planes that only touch the boundary.
3. For g ∈ I_h, Δ_{gc} is the image of Δ_c under the orthogonal map g, which permutes P. So rank D₂(gc) = rank D₂(c). If rank D₂(c) < 27 with c ∈ I°, then Δ_A(gc) = 0 for every g, so c ∈ B := ∩_{g∈I_h} g⁻¹Z.
4. B is the intersection of 120 unions of affine planes. Computed exactly, it consists of 53 points (`step5_orbit.py`). Of these, 21 lie in I°: the origin, and the I_h orbit of size 20 made of (φ−1)(±1, ±1, ±1) and the cyclic permutations of (0, ±1, ±(2−φ)). These are the vertices of a dodecahedron scaled by 1/φ.
5. At these 21 points the exact rank of D₂ is 27 (`rank_badpoints.sing`). ∎

The 12 interior planes of Δ_A are artefacts of the row and column choice; D₂ has rank 27 on them (`rank_tests.sing`). They include the 7 "pentagon planes" x·pᵢ = R²/√5, each spanned by the five neighbours of a vertex.

**Corollary B (projective orbit).** Let g be a projective map that is admissible on I (h > 0 on I), and let c′ be any point in the interior of conv(gP) = g(I). Cone the faces of g(I) from c′. The resulting star has dim S¹₂ = 13: three modes beyond the global quadratics.

*Proof.* c = g⁻¹(c′) lies in I°, and Δ(gP, c′) = gΔ_c. Apply Lemma 1 and Theorem A. ∎

This upgrades the plan's "exact at samples" entry (modes survive any centre move and any projective map of the outer points) to a proof: the modes persist on the whole admissible projective orbit, for every interior centre.

*Remark (C¹₂ cofactor form, step 8).* This reduction of a vertex star to the plane C¹₂ problem by projection from the interior vertex is due to Whiteley ([W90] §1, p. 3, which covers projections with overlapping cells). Nᵢⱼ(c) is the line through the projective points [pᵢ − c] and [pⱼ − c] in RP². So D₂(c) is Whiteley's C¹₂ cofactor matrix of the icosahedron graph at these 12 points, and ker D₂(c) is its self-stress space.
- Generically, a triangulated sphere is isostatic in this matroid: 30 = 3·12 − 6 edges and no stress [CJT22, NSW21 §8.4].
- Theorem A says that the projection from **every** interior point has exactly 3 stresses.
- Known causes of special position do not apply: coincident face planes [DV21], Morgan–Scott-type concurrence [W90, WZD26], and points on a conic. The 12 points lie on no conic (checked exactly).
- See `LITERATURE.md`.

## 3b. Geometric proof of Theorem A and explicit modes (supplement)

`supplement/Icosahedral-star.md` (user-supplied, 14 Dec 2026) gives a proof that needs no minors. I re-checked it line by line and recomputed every step with independent code (`verify_allcentres.py`).

- **Gradient form.** Write a homogeneous quadratic piece as B_f(X, X) and put gᵢ = B_f(vᵢ, ·) with vᵢ = pᵢ − c. C¹ makes gᵢ independent of the face, and the complete system is gᵢ·vⱼ = gⱼ·vᵢ on the 30 edges, with 36 unknowns. This is Kalai's hyperconnectivity matrix of the icosahedron graph at the vectors vᵢ. Then dim 𝒮₂ = 36 − rank, and the 6 global quadratics are the gᵢ = A vᵢ with A symmetric.
- **Explicit modes.** Let Hᵢ = φ − pᵢ·c. This is a multiple of the signed distance from c to the pentagon plane of vertex i, and Hᵢ ≠ 0 means c is off that plane. For any b ∈ R³, put gᵢ = b + (b·pᵢ/Hᵢ) pᵢ. Then gᵢ·vⱼ = b·(pᵢ + pⱼ − c), which is symmetric because pᵢ·pⱼ = φ on every edge. **This is the persistence mechanism: the edge inner product is constant.**
- **Exceptional centres.** If Hᵢ = 0, take b ⊥ pᵢ and let the coefficient aᵢ be free. The vertices with Hᵢ = 0 always lie in one face (exceptional-set lemma), so the parameter count stays 3. The extra mode at a vertex with Hᵢ = 0 is the truncated power ½ max(0, pᵢ·(x − c))².
  - The **20-point orbit of §3 is exactly the set of triple points**, where three pentagon planes meet. There Z is a face and all three modes are truncated powers.
  - The origin is not exceptional. It lies in B only because of the particular minor chosen.
- **Rank 27 at every c ∈ I°.**
  - A row dependence w (antisymmetric on edges) has to satisfy Σⱼ wᵢⱼ pⱼ = 0. This condition does not depend on c, by the exceptional-set lemma.
  - Using the Galois-conjugate icosahedron p′ (φ ↦ 1 − φ), the solutions are exactly wᵢⱼ = p′ⱼ·A p′ᵢ with A skew.
  - So there are exactly 3 dependencies, rank = 27, dim 𝒮₂ = 9 = 6 + 3.

The minor-and-orbit proof of §3 and this proof are independent. Each confirms the other.

## 4. The modes as functions of c

- **Kernel module.** Over K[cx, cy, cz], ker D₂ is generated by 27 polynomial vectors of degrees 8, 13⁷, 14⁸, 15⁷, 16³ and 17 (`kernel36.sing`, file `kernel36_syz.txt.gz`). M·S = 0 holds as a polynomial identity on all 72 rows. The first three generators S₁, S₂, S₃ (degrees 8, 13, 13) are linearly independent at c = (1/7, −2/9, 1/11), so they span ker D₂(c) off a proper algebraic subset.
- **S₁ is the a = c mode.** Every entry factors as S₁,ᵢⱼ = det(pᵢ, pⱼ, c)·hᵢⱼ(c), with hᵢⱼ irreducible of degree 7 and hᵢⱼ(0) = φ¹⁶ for all 30 edges. Hence S₁ = φ¹⁶ (nᵢⱼ·c) + O(|c|²). At c = 0 the modes are qᵢⱼ = nᵢⱼ·a ([R] §2), and S₁/|c| tends to the mode with a in the direction of c.
- **No small symmetric formula.** Write the modes as K(c)·a with K I_h-equivariant (§1 action, a in the natural representation). No such K of degree ≤ 7 exists (`equivariant_kernel.py`, exact linear algebra). By the generator degrees, none exists below degree 13 either, since every kernel vector of degree < 13 is a multiple of S₁. On a generic line c = c₀ + t·v the kernel is free with generators of degree 7, 7 and 8, and all entries are irreducible.
- **Local structure.** Claim A (the shifted-pentagon reduction (Nᵢⱼ·y) = (uⱼ − sᵢ)·z⊥ with sᵢ = (1−α)R²c⊥/(R² − pᵢ·c), α = 1/√5) holds as a polynomial identity after clearing R² − pᵢ·c (`claimA.sing`, all 60 vertex–neighbour pairs). Claim B, the closed-form local solution space, was verified symbolically in the earlier session; that script was lost and should be rebuilt. The first-order formula C remains numerical only.

## 5. Structure of the modes

At c = 0: for each of the 6 antipodal axes ±p_k, the mode a = p_k (qᵢⱼ = det(pᵢ, pⱼ, p_k)) vanishes exactly on the 10 edges at p_k and −p_k. Indeed det(pᵢ, pⱼ, p_k) = 0 iff p_k lies in the plane through 0, pᵢ, pⱼ, and the only edges with that property touch ±p_k. So it is supported on the other 20 edges.

Perturbation (exact elimination, `hdr_*.sing` with offsets (1/7, 2/9, −1/5) on p₀ and (−1/6, 1/8, 1/9) on the second vertex; each checked at c = 0, (1/7, −2/9, 1/11) and (−1/5, 1/4, 1/3)):

| Vertices moved | dim ker D₂ |
|---|---|
| p₀ | 1 |
| p₀ and its antipode p₉ | 1 |
| p₀ and a neighbour p₁ | 0 |
| p₀ and the non-adjacent, non-antipodal p₃ | 0 |

So moving a vertex kills the two modes that touch it. At c = 0 the survivor is the a = p₀ mode, supported on 20 edges. At a displaced centre the survivor vanishes only on the 5 edges at p₀ and is supported on 25 edges. The 20-edge support is special to c = 0.

## 6. Higher degree

**Theorem C.** For every c ∈ I° and all d ≥ 2

  dim S¹_d(Δ_c) = 30·C(d+1, 3) − 10·C(d+3, 3) + 36d + 11,

the same formula as at c = 0 (13, 39, 105, 231 for d = 2, …, 5).

*Proof.* rank D₃(c) = 74 for every c ∈ I° (below). Then [R] §3 applies verbatim. Its two hypotheses hold for every c ∈ I°. First, Jᵢ = (uᵢ, vᵢ)², which needs at least 3 distinct planes through the ray from c to pᵢ: the five neighbours project to five directions in strict cyclic order around the ray, so at most two antipodal pairs can share a plane. Second, J = (x, y, z)², which needs at least 3 distinct rays. The module B is then generated in degrees 2 and 3, and im D₃ = B₃ (dim B₃ = 74) propagates to all degrees m ≥ 3. Degree 2 is Theorem A. ∎

**rank D₃ = 74 on all of I° (supplement §3).**
- **Unknowns.** Polarise the cubic pieces as symmetric trilinear forms T_f. The unknowns are gᵢ = T(vᵢ, vᵢ, ·) (36 of them) and t_f = T_f(vᵢ, vⱼ, v_k) (20 of them), so 56 in all.
- **Equations.** C¹ leaves one scalar equation per edge: T_f(vᵢ, vⱼ, v_l) = t_{f′}.
  - By Cramer, its coefficients on gᵢ, gⱼ are Cᵢ = det(v_l, vⱼ, v_k) and Cⱼ.
  - Cᵢ is proportional to Hᵢ, because l, j, k are consecutive vertices of i's regular pentagon.
- **Row dependencies.** After removing a face F ⊇ Z, the dependency equations at the 9 remaining vertices form a **fixed** 27 × 27 matrix M_F with entries from the pᵢ alone (eq. (5) of the supplement).
  - Its determinant is 8 536 064 + 13 811 712 φ ≠ 0 for F = (0,1,2), and the 20 faces give determinants that agree up to sign.
- **Conclusion.** All 30 cubic equations are independent, so dim 𝒮₃ = 26, dim ker D₃ = 16 and rank D₃ = 74.

**Checks.**
- I recomputed the determinant exactly with my own code for all 20 faces (`verify_allcentres.py`).
- The supplied `fixed27.json` gets ACCEPT from both the Python and the Rust ecc-prover verifiers.
- My own construction of the cubic system has rank 30 at six centres, with |Z| = 0, 1, 2, 3.
- The Singular ranks of D₃ at 27 centres (`rank_d3_points.sing`) agree.
- **Propagation test:** exact rank D₄ = 129 = 11·15 − 36 and rank D₅ = 195 = 11·21 − 36 at four centres, including the origin and the triple point (`rank_d4_pts.sing`, `rank_d5_pts.sing`). These match the predicted im D_m = B_m.

## 7. Exact versus numerical

| Statement | Status |
|---|---|
| Lemma 1, Corollary B | proof |
| Theorem A (all c ∈ I°) | proof plus exact finite computation |
| Kernel module, S₁ = a = c mode, h(0) = φ¹⁶ | exact |
| No equivariant K of degree < 13 | exact (degree ≤ 7 by direct search, the rest by generator degrees) |
| Claim A | exact; Claim B exact but its script needs rebuilding; Claim C numerical |
| Perturbation table | exact at 3 centres |
| Theorem A, second proof (explicit modes, conjugate icosahedron) | proof; every step re-checked by independent exact code |
| Theorem C (cubic rank 74, all degrees, all c ∈ I°) | proof plus one fixed exact determinant (two independent implementations, ECC ACCEPT); D₄, D₅ ranks agree with the formula at 4 centres |

## 8. Next

Steps 1–8 are done.
- Step 7 is the ecc-prover certificates. They live in a private repository and are not included here.
- Step 8 is the literature check (`LITERATURE.md`). Lemma 1 is classical, the setting is the C¹₂ cofactor matroid, and Theorem A was not found in the literature.
- The supplement (`supplement/`) closes both questions that were open: the geometric reason for the 3 modes (constant edge inner product, §3b), and the cubic rank on all of I° (Theorem C).

Remaining before any outside use:
1. An independent human review of the supplement's arguments, especially the exceptional-set lemma, the orientation argument for Cᵢ, and the generation of B in degrees 2 and 3.
2. Whiteley's 1990 draft and 1996 chapter have now been read (`LITERATURE.md` §8). The cone-projection reduction is his. Neither contains the icosahedral result or a special position stable on an open set. Asking him directly is optional; it would catch his unpublished trivariate-cone work.
3. The fixed-determinant lemma is formalised in Lean for all 20 faces (`lean/IcoFixed27.lean`, axioms propext/Choice/Quot.sound only). The exceptional-set lemma is also formalised (`lean/IcoExceptional.lean`, with c in Mathlib's interior of the convex hull). The conjugate-icosahedron step is formalised too (`lean/IcoConjugate.lean`): at every interior centre, system (1) has exactly 3 row dependencies, so rank 27 (`finrank_solC`). The Cramer step is formalised too (`lean/IcoCubic.lean`, `cubic_independent`): at every interior centre the 30 cubic edge equations are independent, so rank D₃ = 74. Still paper-only: the identification of C¹ splines with the gradient and trilinear systems, and the degree propagation of §4.

Suggested title: *Centre-independent dimensions of C¹ splines on the icosahedral vertex star.*
