# Step 8: literature check

14 Dec 2026. Web search plus reading of the open-access sources listed below. This is not a full survey. Several key sources are unpublished drafts or books that I could not read (see "Not read"). **Verdict: the general framework is classical; the specific result (Theorem A) was not found anywhere.** Before any outside use, the unread sources below should be checked by someone with library access, ideally Whiteley himself.

## 1. What is classical

### 1a. Lemma 1 (projective invariance) is classical

- **Homogenization.** The Billera–Rose homogenization gives S^r_d(Δ) ≅ S^r(Δ̂)_d, where Δ̂ is the cone over Δ × {1} in R⁴ [BR91; stated as "it is known" in DV21, eq. (3)].
- **Why this gives Lemma 1.** A projective map g = M with h > 0 on Δ is a linear map of R⁴ that sends the cone Δ̂ onto the cone over gΔ, because positive rescaling keeps the cone. An invertible linear map preserves homogeneous C^r splines of each degree, and that is Lemma 1.
- **Our proof is the same argument.** Our proof (Φs = h^d · s∘g) is this argument written out in coordinates.
- **Whiteley.** For bivariate C¹₂ cofactors, Whiteley proved projective invariance [W96, Thm 11.3.2, as cited in CJT22 §5.3]. The Nixon–Schulze–Whiteley survey restates it for "cofactor matroids arising from multivariate splines" [NSW21, abstract and Part III].
- **A known gap.** CJT22 point out a gap: "a rigorous proof seems to require a precise understanding of how the projective transformation changes the motion space. Whiteley's proof … uses a self-stress argument." That issue concerns the motion space. For spline dimension (= stress space) the homogenization proof above is complete.
- **Action:** in the write-up, state Lemma 1 as known and cite [BR91] and [W96]. Do not present it as new.

### 1b. D₂(c) is a C¹₂ cofactor matrix

- **The identification.** Each interior face through c and pᵢ, pⱼ has the plane Nᵢⱼ·X = 0 with Nᵢⱼ = (pᵢ − c) × (pⱼ − c). That is the line joining the projective points [pᵢ − c] and [pⱼ − c] in RP². The cofactor (Nᵢⱼ·X)² depends only on these projective points; rescaling pᵢ − c changes it by a positive factor.
  - So D₂(c) is, up to row and column scaling, the transposed **C¹₂ cofactor matrix** of the icosahedron graph G with the points [pᵢ − c] ∈ RP².
  - ker D₂(c) is its space of **C¹₂ self-stresses**. This is Whiteley's bivariate C¹₂ spline matroid, written projectively [W91, W96; CJT22 §2.1: "S²₁(Δ) … is linearly isomorphic to the left kernel of C²₁(G,p)"].
- **What the literature says about this matroid.**
  - The C¹₂ cofactor matroid is an abstract 3-rigidity matroid of rank 3n − 6. It is the unique maximal one [CJT22, Thm 1.2, which proves Whiteley's maximality conjecture for d = 3].
  - Triangulated spheres are generically rigid in it [NSW21 §8.4, via vertex splitting].
  - The icosahedron graph has |E| = 30 = 3·12 − 6, so it is generically **isostatic**: no self-stresses.
- **What Theorem A says in this language.**
  - For every interior c, the cofactor framework (G, [pᵢ − c]) has exactly **3 self-stresses** where generically there are none. It also has 3 non-trivial C¹₂ infinitesimal motions (36 − 27 = 9 = 6 trivial + 3).
- **Agreement with the generic vertex-star result.** Whiteley's argument, as used by DiPasquale–Villamizar [DV21, Thm 1.3 and abstract], shows: "the only splines of degree at most (3r+1)/2 on a generic closed vertex star are global polynomials." For r = 1, d = 2, the generic star has dim S¹₂ = 10. Theorem A gives 13 for the icosahedral boundary at **every** interior centre, so this is a non-generic effect that is stable as c moves.

### 1c. Maxwell–Cremona

- The plan expected the pentagon condition to be a stress or lifting condition. In the C¹₂ language the splines **are** the liftings: C¹₂ self-stresses correspond to C¹ piecewise-quadratic functions, the analogue of Maxwell's stress ↔ piecewise-linear lifting correspondence [W96; NSW21 Part III].
- The classical bar-framework Maxwell–Cremona theory [e.g. arXiv 2312.09891, 2311.12946] covers r = 0, d = 1 and gives nothing more here.
- So "it is a lifting" is a restatement, not an explanation. The open question is why this framework is stressed.

## 2. Known mechanisms that do *not* explain Theorem A

| Mechanism | Source | Why it does not apply |
|---|---|---|
| Coincident face planes (several faces in one plane through the centre) | Symmetric octahedron with 7 instead of 6 homogeneous quadratic C¹ splines [DV21, Ex. 3.8]; bipyramid with coplanar faces [DV21 §6.2] | At a generic c no two of the 30 interior face planes coincide. The 3 modes persist on the whole open interior. |
| Concurrence of auxiliary lines (Morgan–Scott) | Whiteley 1990 draft [W90, Ex. 4]; Wu–Zheng–Deng [WZD26, Thm 2.1, Cor 2.2] | Planar Morgan–Scott with one extra spline on the hypersurface S = T. A codimension-1 condition, not an open set. |
| Points on a conic (analogue of the Bolker–Roth conic flexes) | Classical for bar frameworks [NSW21 §7.3] | Checked exactly: the 12 points [pᵢ − c] lie on no conic at c = (1/7, −2/9, 1/11) or (2/5, 1/3, −1/4). The 12 × 6 conic-condition matrix has rank 6 in both cases. |
| Tensegrity self-stress of "the icosahedron" | Tensegrity literature | A different graph (6 struts and 24 cables), so it is unrelated. |

Additional facts and checks:

- **The centred star is degenerate in the planar picture.** At c = 0 we have p₉ = −p₀ and so on, so the 12 points collapse to **6 projective points, each counted twice**. As a planar framework the centred star is degenerate, with coincident joints.
- **No conic fits even the 6 points.** At the centred star, the 6 points [pᵢ] are the 6 axes of the icosahedron. No conic passes through them: the 6 × 6 conic-condition matrix has determinant −320 − 144√5 ≠ 0 (exact).
- **The source of the 3 stresses is still unexplained.** Theorem A says they survive when the 6 doubled points split into 12 as c moves into the interior.

## 3. What was not found (as far as this search reaches)

1. The icosahedral vertex star in any spline paper, in any degree.
2. Any result in which a stressed C¹₂ configuration (or an extra trivariate C¹ quadratic spline) persists for **all** positions of the interior vertex in an open region, rather than on a hypersurface.
3. The computation dim S¹₂ = 13 for the centred icosahedral star. Spherical-spline papers that use icosahedral triangulations work in degree ≥ 3r + 2. The quadratic G¹ sphere papers [2606.25697, 2104.12496] are about G¹/G⁰ approximation, not C¹ dimension.

**Provisional conclusion:**

- **Theorem A appears to be new.** That is: rank 27 for all c in I°, and with Corollary B, on the whole admissible projective orbit.
- **The structural facts may be in the unread sources.** These are the 3-dimensional stress space at the centred star and its I_h decomposition. W90 and W96 are the most likely places.

## 4. Not read (check before any priority claim)

| Source | Why it matters |
|---|---|
| [W90] W. Whiteley, *The Geometry of Bivariate C¹₂-Splines*, unpublished draft, 23 Feb 1990, 64 pp. | The main source on special-position C¹₂ stresses. It may contain symmetric examples. |
| [W96] W. Whiteley, "Some matroids from discrete applied geometry", in *Matroid Theory* (Seattle 1995), Contemp. Math. 197, AMS 1996, pp. 171–311. Chapter 11 covers cofactor matroids and Thm 11.3.2. | The full bibliographic entry is from memory, not yet verified. |
| [NSW21] A. Nixon, B. Schulze, W. Whiteley, "Rigidity through a projective lens", *Appl. Sci.* 11 (2021) 11946, §11 (Part III: splines, coning, C¹₂ on plane graphs). | Open access. §11 was not reachable in this session. |
| [ANS96] P. Alfeld, M. Neamtu, L. L. Schumaker, "Dimension and local bases of homogeneous spline spaces", *SIAM J. Math. Anal.* 27 (1996) 1482–1501. | Homogeneous splines on fans and spherical triangulations. Its dimension formula holds for d ≥ 3r + 2 only. |
| [ASW93] P. Alfeld, L. L. Schumaker, W. Whiteley, "The generic dimension of the space of C¹ splines of degree d ≥ 8 on tetrahedral decompositions", *SIAM J. Numer. Anal.* 30 (1993) 889–920. | Generic only, so unlikely to contain this. |

## 5. Sources read or used

- [BR91] L. J. Billera, L. L. Rose, "A dimension series for multivariate splines", *Discrete Comput. Geom.* 6 (1991) 107–128.
- [CJT22] K. Clinch, B. Jackson, S. Tanigawa, "Abstract 3-rigidity and bivariate C¹₂-splines I: Whiteley's maximality conjecture", *Discrete Analysis* 2022:2, [arXiv:1911.00205](https://arxiv.org/abs/1911.00205). Part II: [arXiv:1911.00207](https://arxiv.org/abs/1911.00207).
- [DV21] M. DiPasquale, N. Villamizar, "A lower bound for splines on tetrahedral vertex stars", *SIAM J. Appl. Algebra Geom.* (2021), [arXiv:2005.13043](https://arxiv.org/abs/2005.13043), [doi:10.1137/20M1341118](https://epubs.siam.org/doi/10.1137/20M1341118).
- [W91] W. Whiteley, "The combinatorics of bivariate splines", *Applied Geometry and Discrete Mathematics*, DIMACS Ser. 4, AMS 1991, pp. 587–608. Cited via DV21 [36].
- [WZD26] Wu, Zheng, Deng, "A geometric criterion for the dimension of Morgan–Scott spline spaces S^r_{2r}(Δ_MS)", [arXiv:2610.21192](https://arxiv.org/abs/2610.21192).
- [NSW21] (partly read) [mdpi.com/2076-3417/11/24/11946](https://www.mdpi.com/2076-3417/11/24/11946).
- Bar-framework Maxwell–Cremona: [arXiv:2312.09891](https://arxiv.org/abs/2312.09891), [arXiv:2311.12946](https://arxiv.org/abs/2311.12946).

The bibliographic entries for BR91, W91, ANS96 and ASW93 come from reference lists that I extracted but did not check word for word.

## 6. Consequences for the write-up

1. **Lemma 1:** state it as known (homogenization), with a one-line proof and citations.
2. **Reframe Theorem A as a C¹₂ statement.** For every c ∈ I°, the C¹₂ cofactor framework of the icosahedron graph at [pᵢ − c] has a 3-dimensional stress space (generic: 0). This connects the result to the rigidity community, which is the natural audience.
3. **Open question worth posing:** a geometric reason for the 3 stresses.
   - Why can a 3-parameter family of projections of one 3D point set never lose them?
   - In abstract-3-rigidity language: is there a 3D bar-framework analogue (an icosahedron with 3 extra motions) that Whiteley's correspondences would carry over?
4. **Contact Whiteley before claiming novelty.** W90 is unpublished, and he is the person most likely to know whether this example exists.

## 7. Update after the all-centres supplement (14 Dec 2026)

Verified by reading the source text this time:
- **[NSW21] Proposition 12** (§11.2, p. 87), verbatim: "Given the graph of a triangulated sphere with n vertices, realised at a generic configuration in P², the rank of the C²₁-cofactor matrix is 3n − 6 = |E|." It is attributed to Whiteley [W91] and to W. Whiteley, "A matrix for splines", in *Progress in Approximation Theory*, Academic Press 1991, pp. 821–828.
  - The same section states that the cofactor spline spaces "are projectively invariant [22,24]". Here [22] is W91 and [24] is Whiteley, *The Geometry of Bivariate Splines*, dated 1987 on ResearchGate in NSW21's list; other sources date the draft 23 Feb 1990.
  - [W96] is confirmed as *Contemp. Math.* 197, AMS 1996, pp. 171–311.
- **Kalai's hyperconnectivity matrix.** The row for edge ij has p_j in the block of vertex i and −p_i in the block of vertex j. This is from L. Crespo Ruiz and F. Santos, "Bar-and-joint rigidity on the moment curve coincides with cofactor rigidity on a conic", *Combinatorial Theory* 3(1) (2023) #15, Def. 1.3. The supplement's gradient system (1) is exactly this matrix for the icosahedron graph at the vectors vᵢ = pᵢ − c.

## 8. Whiteley's own sources, now read (user-supplied, 14 Dec 2026)

**[W90] W. Whiteley, *The Geometry of Bivariate C¹₂-Splines*, draft dated 23 Feb 1990, 64 pp.** (Unpublished; not redistributed here.)
- **§1, p. 3:** "The analysis of trivariate 'vertex cones', with a single vertex adjacent to all interior 2-faces, is equivalent to an analysis of the 'plane complex' created by projection from this vertex."
  - The same page continues: "If the special vertex is inside the domain, the projection may be a cell disc with 'boundary conditions' … which completes the disc to a spherical polyhedron … the projection may create overlapping cells and a tangled web … Our methods and results will apply, without difficulty, to all such projections."
  - **So our reformulation (§1b: D₂(c) is the C¹₂ cofactor matrix of the projection from c) is classical and is due to Whiteley.** It must be credited to him, not presented as ours.
- **§6, Cell Spheres (pp. 30–33):**
  - Prop. 15: the row dependencies of M¹₂(Δ) are isomorphic to the splines with s⁰ = 0. It also remarks that a projective transformation induces an isomorphism.
  - Prop. 16: for a generic triangulated cell sphere the rows are independent.
  - Cor. 17: "A cell sphere with its vertices in generic position has only the trivial C¹₂-splines."
  - All three are confirmed as the supplement cites them.
- **Special positions in the draft:** each is a codimension condition (a hypersurface).
  - The octahedral triangulated triangle is special exactly when aa′, bb′, cc′ are concurrent, equivalently six lines tangent to a conic (§3, Ex. 3, Morgan–Scott type).
  - Its reduced conditions are irreducible for an infinite class (Thm 9).
  - A "regular arrangement" with non-trivial splines appears in §5, Fig. 11.
  - There is **no icosahedron**, and no example where special position persists on an open set.
- **§12:** connections between trivariate splines on cones and bivariate splines on the projections are deferred to "a future paper".

**[W96] Whiteley, "Some matroids from discrete applied geometry", Contemp. Math. 197 (1996).** The full text was pasted by the user.
- **Thm 11.3.2** (M^{s−1}_s Projective Invariance Theorem): G(p̃) and G(T(p̃)) have isomorphic spaces of C^{s−1}_s-cofactors for any invertible 3 × 3 matrix T. Confirmed.
- **Thm 10.2.8:** the graph of any triangulated sphere is generically C¹₂-rigid and C¹₂-independent (Billera's Theorem). **Remark 10.1.8:** C¹₂-cofactors correspond to C¹₂-splines.
- **Special positions:**
  - Remark 2.2.4: K₃,₃ is dependent iff its points lie on a conic, and the Desargues condition gives the other example.
  - Example 16.1.1: a *centrally symmetric* octahedron with shaft carries a skeletal 3-stress, which is the trivariate C⁰₁ analogue. That condition is again a concurrency condition, so codimension ≥ 1.
  - The icosahedron appears only in Remark 9.2.4, as a generic **basis** of 3-rigidity.

**Updated verdict.**
- **Classical:** Lemma 1 (Billera–Rose; W96 Thm 11.3.2); the reduction of vertex stars to projected plane C¹₂ frameworks (W90 §1); generic independence (W90 Prop. 16 and Cor. 17, W96 Thm 10.2.8).
- **Not found in any source read:** W90, W96, NSW21, CJT22, DV21, WZD26, Crespo Ruiz–Santos.
  - A special position that is **stable on an open set of projection centres**: Theorem A and Theorem C.
  - The explicit modes and their mechanism (constant edge inner product).
- **Novelty:** we can now state it with reasonable confidence for this literature, with "to our knowledge". Asking Whiteley is still worthwhile because of his unpublished "future paper" on trivariate cones, but it no longer blocks anything.

The supplement's §5 settles the conic question for every interior centre: there is no common conic, not even a degenerate one. My exact checks at three centres agree.
