# Icosahedral quadratic modes at a moving centre: results so far

14 Dec 2026. Working status table. The plan file and the earlier local-formula note are not included in this repository.

All computations are exact over K = Q(φ), φ² = φ + 1 (√5 = 2φ − 1), in Singular 4.4.1. In the scripts, `a` stands for φ. Vertex order and edge orientation are those of `computations/star_audit.py` (index 9 is −p₀). `build_d2.py` writes `d2_header.sing`, which builds D₂(c) as a 72 × 30 matrix with entries in K[cx, cy, cz]. Column ij holds the coefficients of (Nᵢⱼ·X)², with Nᵢⱼ = (pᵢ − c) × (pⱼ − c) = pᵢ × pⱼ + c × (pᵢ − pⱼ), so every entry has degree at most 2 in c.

## Status by plan step

| Step | Result | Script | Status |
|---|---|---|---|
| 1. Save work, correct note | Note and plan saved here. The cloud scratch scripts are lost and were rebuilt below | none | done |
| 2. Claim A exact | (R² − pᵢ·c) Nᵢⱼ·y = (R² − pᵢ·c)(uⱼ − sᵢ)·z⊥ holds as a polynomial identity in c and y, for all 60 vertex–neighbour pairs | `claimA.sing` | **exact** |
| 3. Exact kernel of D₂(c) | The kernel module over K[c] has 27 generators of degrees 8, 13⁷, 14⁸, 15⁷, 16³, 17. M·S = 0 is verified on all 72 rows | `kernel36.sing` → `kernel36_syz.txt.gz` (21 MB uncompressed) | **exact** |
| 4. Independent check | M·S = 0 as polynomials. Generators 1, 2 and 3 have rank 3 at c = (1/7, −2/9, 1/11), so their 3 × 3 minor is a nonzero polynomial | `pick3.sing`, `global_minor.sing` | **exact** |
| 5. Exactly 3 on the whole interior | rank D₂(c) = 27, so exactly 3 modes, for **every** c in the open interior; proof below | `minor_global.sing`, `check_minorA.sing`, `step5_orbit.py`, `rank_badpoints.sing` | **exact** |
| 6. Write-up | `WRITEUP.md`: projective-invariance lemma with proof, Theorem A, Corollary B (whole admissible projective orbit), structure, Proposition C for d ≥ 3. The cubic rank 74 is exact at 27 centres; the full-interior proof is open (degree-148 minor too large) | `build_dm.py`, `rank_d3_points.sing`, `hdr_*.sing` | draft |
| 7. ecc-prover certificates | dim ker D₂(c) = 3 exactly at 4 centres: (1/7, −2/9, 1/11), (2/5, 1/3, −1/4), (−3/4, 1/5, 2/7), (φ−1)(1,1,1). The lower bound is 6 Lean witnesses (144 × 60, `decide +kernel`); the upper bound is a 27 × 27 minor mod 2⁶¹ − 1 (Python and Rust ACCEPT). 5 negative controls are rejected | ecc-prover certificates (private repository, not included) | **done** |
| 8. Literature check | Lemma 1 is classical (Billera–Rose homogenization; Whiteley's projective invariance). D₂(c) is the C¹₂ cofactor matrix of the icosahedron graph at [pᵢ − c] ∈ RP², generically isostatic. Theorem A not found. Known causes (coincident planes, Morgan–Scott concurrence, conics) excluded. Whiteley's 1990 draft (§6, Props 15–17) and 1996 chapter (Thm 11.3.2, Thm 10.2.8) read in full afterwards: the cone-projection reduction is Whiteley's; no icosahedral or open-set special position found | `LITERATURE.md` | done |
| Supplement: all-centres proof | (a) A second proof of Theorem A with explicit modes gᵢ = b + (b·pᵢ/(φ − pᵢ·c)) pᵢ; the special 20-point orbit is the set of triple points of pentagon planes. (b) **rank D₃ = 74 for every c ∈ I°** via one fixed 27 × 27 determinant 8 536 064 + 13 811 712 φ, so Theorem C (the dimension formula in all degrees) holds unconditionally. Re-checked with independent code; `fixed27.json` gets ACCEPT from both verifiers; exact rank D₄ = 129 and D₅ = 195 agree with the formula | `supplement/`, `verify_allcentres.py`, `rank_d4_pts.sing`, `rank_d5_pts.sing` | **proof, independently checked** |
| Lean: fixed-determinant lemma | `fixed27_det_ne_zero`: for all 20 faces F, the real 27 × 27 matrix M_F of supplement eq. (5) (φ = `Real.goldenRatio`, edges computed from p_i·p_j = φ) has det ≠ 0. Mod-11 inverse certificates checked by `decide +kernel`, transferred to ℝ via X² − X − 1 and the irrationality of φ. Axioms: propext, Classical.choice, Quot.sound only; 97 s; corrupted certificates rejected | `lean/IcoFixed27.lean`, `lean/gen_fixed27.py`, `lean/README.md` | **Lean-verified** |
| Lean: exceptional-set lemma | `exceptional_set`: for c in `interior (convexHull ℝ (range p))`, the vertices with p_i·c = φ lie in one face. `face_det_ne_zero`: the face vectors are independent. `exceptional_support`: weights supported there with Σ s_i p_i = 0 vanish. Axioms: propext, Classical.choice, Quot.sound only; 8 s; weakened control rejected | `lean/IcoExceptional.lean`, `lean/IcoCommon.lean`, `lean/lakefile.toml` | **Lean-verified** |
| Lean: conjugate-icosahedron step | `finrank_solC`: for every c in the interior, the row dependencies of the gradient system (1) form a 3-dimensional space, so (1) has rank 27. Dependencies are exactly w_ij = x·(p′_i × p′_j) = p′_j·A p′_i (A skew), with p′ the Galois conjugate. Axioms: propext, Classical.choice, Quot.sound only; about 35 s; the non-conjugate identity is decided false | `lean/IcoConjugate.lean` | **Lean-verified** |
| Lean: Cramer step | `cubic_independent`: at every interior c, the 30 cubic edge functionals (unknowns g ∈ ℝ^{36}, t ∈ ℝ^{20}; Cramer expansion of v_l) have no nonzero row dependency, so rank 30 and rank D₃ = 74. `alpha_eq`, `beta_eq`: C_i = μ_e H_i and C_j = μ_e H_j with one constant μ_e = ±2. Uses `exceptional_set` and `fixed27_injective`. Axioms: propext, Classical.choice, Quot.sound only; about 8 s; the opposite-sign variant is decided false | `lean/IcoCubic_template.lean`, `lean/gen_cubic.py` | **Lean-verified** |

Step 3 note: the 72-row `syz` did not finish in 10 minutes. The 36-row version keeps only the rows X², XY, Y² of each vertex. That has the same kernel over K(c), and the check M·S = 0 on all 72 rows shows the two kernel modules agree over K[c]. It took 824 s.

## Closed form

- The three generators S₁, S₂, S₃ of `kernel36_syz.txt.gz` span ker D₂(c) for generic c. Their degrees in c are 8, 13 and 13.
- **S₁ is the a = c mode.** Every entry is divisible by nᵢⱼ·c = det(pᵢ, pⱼ, c): S₁,ᵢⱼ = det(pᵢ, pⱼ, c)·hᵢⱼ(c), with hᵢⱼ an irreducible polynomial of degree 7 (`gen1_factor.sing`). S₁ vanishes at c = 0, as it must.
- **There is no I_h-equivariant 3-parameter family K(c)·a of degree < 13.** The equivariant ansatz in `equivariant_kernel.py` (one edge row plus the symmetry) has no solutions for degree ≤ 7. The minimal generators explain why: every kernel vector of degree below 13 is a polynomial multiple of S₁.
- Along a generic line c = c₀ + t·v, the kernel is free over K[t] with generators of degree 7, 7 and 8, and every entry is irreducible.

## Denominator of the pivot-normalised form

With pivot edges (0,1), (3,8), (10,11), the 3 × 3 minor of (S₁, S₂, S₃) has degree 33. It factors as

- 15 icosahedron face planes, none of which meets the interior;
- 7 pentagon planes {x : x·pᵢ = R²/√5}, spanned by the 5 neighbours of a vertex, which do cut the interior;
- the plane cz = 0 and one irreducible factor of degree 10. These come from S₂ and S₃ not spanning the full kernel lattice: the same minor on a generic line has degree 22 = 15 + 7.

D₂(c) has rank exactly 27 at interior points on a pentagon plane (at the centre and off it) and on cz = 0. So those zeros come from the pivot choice, not from a jump in the kernel.

## Step 5 (earlier plan, superseded by the proof below)

Show that some 27 × 27 minor of D₂(c), or a few of them together, has no common zero in the interior. Its degree is at most 54. The pivot analysis suggests that face planes are the natural exceptional set, and they lie outside the interior. A cheaper equivalent: in the interior, claim B gives a 30 × 24 edge system E(c) for the bᵢ, with denominators R² − pᵢ·c > 0. Rank 21 of E(c) is equivalent to rank 27 of D₂(c).

## Files

`build_d2.py`, `d2_header.sing`: D₂(c). `d2_line.sing`: D₂ on a line. `claimA.sing`: step 2. `kernel36.sing`, `kernel36.out`, `kernel36_syz.txt.gz`: step 3. `pick3.sing`, `picked.txt`, `global_minor.sing`, `global_minor_factors.txt`, `gen1*.sing`, `gen1.txt`: step 4 and structure. `equivariant_kernel.py`, `eqk_*.sing`: equivariant ansatz. `line_kernel.sing`, `line_den.sing`: line restrictions. `rank_tests.sing`: exact ranks at sample centres.

## Step 5: proof that the rank is exactly 27 on the open interior

**Claim.** For every c in the open interior of the icosahedron, rank D₂(c) = 27. Hence dim ker D₂(c) = 3 and dim S¹₂ = 10 + 3 = 13.

1. **One minor that splits into planes.** Take rows 1,7,13,19,25,31,37,43,49,55,61,2,8,14,20,26,32,38,44,50,56,4,10,16,22,28,34 of the 72 × 30 matrix and drop edge columns 1, 14, 30. The 27 × 27 minor Δ_A(c) has degree 54, and over Q(φ) it is a constant times a product of 29 distinct planes, with multiplicity (`minor_global.sing` → `minorA.txt`). `check_minorA.sing` re-checks this: the product of the factors equals Δ_A exactly, and Δ_A agrees with a direct determinant at three rational centres.
2. **Planes that matter.** A plane meets the open interior exactly when the 12 vertices lie strictly on both sides of it (an exact sign test in Q(φ)). 17 of the 29 planes fail this test: they are face planes or planes that only touch the boundary. 12 planes cut the interior; call their union Z.
3. **Symmetry.** For g ∈ I_h, the star with centre g·c is the image of the star with centre c under the orthogonal map g, which permutes the 12 vertices. So rank D₂(g·c) = rank D₂(c). If the rank dropped at c, Δ_A would vanish at every g·c, so the whole orbit of c would lie in Z. The interior bad set is therefore contained in B = ∩_g g⁻¹Z.
4. **B is finite.** `step5_orbit.py` computes B exactly: an intersection over all 120 elements of a union of affine subspaces, using exact linear algebra over Q(φ). The result is 53 points, with no lines or planes. Exactly 21 of them are strictly inside: the origin, and the 20 points (φ−1)(±1,±1,±1) and cyclic (0, ±1, ±(2−φ)), which are the dodecahedron's vertices scaled by 1/φ (one I_h orbit).
5. **Direct check.** `rank_badpoints.sing` computes the exact rank of D₂ at all 21 points. Every one is 27.

So no interior centre has rank below 27. Generic rank is 27, so the rank never exceeds 27. ∎

Two remarks. The pentagon planes and coordinate planes in Δ_A are artefacts of the row and column choice: the symmetry argument removes them, except at the 21 points checked directly. Outside the open interior the argument says nothing: face planes, and the 32 bad-set points on or beyond the boundary, are not covered.
