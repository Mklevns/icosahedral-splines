# Lean formalisations for the all-centres supplement

| File | Content |
|---|---|
| `IcoCommon.lean` | Shared module. Vertices, edges and faces over `ℤ[φ]`; the map `ev` to any ring; `edges_spec`; `ev_eq_zero` (irrationality); `faces_eq` |
| `IcoFixed27.lean` | The fixed-determinant lemma (supplement §3, eq. (5)), for all 20 faces |
| `IcoExceptional.lean` | The exceptional-set lemma (supplement §1) |
| `IcoConjugate.lean` | The conjugate-icosahedron step (supplement §2): system (1) has exactly 3 row dependencies at every interior centre |
| `IcoCubic.lean` (generated from `IcoCubic_template.lean` by `gen_cubic.py`) | The Cramer step (supplement §3): the 30 cubic edge equations are independent at every interior centre |
| `IcoReduction.lean` | The spline-to-system reductions: homogeneous C¹ splines of degree 2 and 3 have dimension 9 and 26 at every interior centre |
| `IcoTotal.lean` | The homogeneous decomposition: `dim S¹₂(Δ_c) = 13` and `dim S¹₃(Δ_c) = 39` at every interior centre |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | Standalone Lake project: Lean v4.36.0, Mathlib `v4.36.0` (pinned) |

## The full spline spaces (`IcoTotal.lean`)

```lean
theorem IcoTotal.finrank_S1le2 (c) (hc : c ∈ interior (convexHull ℝ (Set.range p))) :
    finrank ℝ (S1le2 c) = 13
theorem IcoTotal.finrank_S1le3 (c) (hc) : finrank ℝ (S1le3 c) = 39
```

- **Pieces.** A piece of degree ≤ 3 about `c` is `(a, L, B, T)`: value `a + L·X + X·BX + T(X,X,X)` and gradient `L + 2BX + 3T(X,X,−)`, with `B` symmetric and `T` a symmetric tensor. Every polynomial of degree ≤ 3 has exactly one such form; this parametrisation is used as the definition. Degree ≤ 2 pieces are `(a, L, B)`.
  - `piece_deriv` proves that the gradient is the derivative along every line.
- **The spaces.** `S1le3 c` and `S1le2 c` require equal values and equal gradients across each of the 30 interior face planes.
- **Separation** (`separate`). Each face plane passes through `c`, so the conditions hold on `uX` for all `u`. Evaluating at `u = 0, 1, −1, 2` (values) and `u = 0, 1, −1` (gradients) separates the homogeneous parts.
  - Constants and linear parts then agree across every interior face, so they are global. The dual graph is connected (`conn`, decided with a breadth-first depth table).
  - The quadratic and cubic parts lie in `Spl2`, `Spl3`.
- **Result.** `S1le3 c ≃ₗ ℝ × ℝ³ × Spl2 c × Spl3 c` gives `1 + 3 + 9 + 26 = 39`, and `S1le2 c ≃ₗ ℝ × ℝ³ × Spl2 c` gives `1 + 3 + 9 = 13`.

## The spline-to-system reductions (`IcoReduction.lean`)

```lean
theorem IcoReduction.finrank_Spl2 (c) (hc : c ∈ interior (convexHull ℝ (Set.range p))) :
    finrank ℝ (Spl2 c) = 9      -- 6 global quadratics + 3
theorem IcoReduction.finrank_Spl3 (c) (hc) : finrank ℝ (Spl3 c) = 26   -- 10 global cubics + 16
```

- **Splines.** Put the origin at `c`. A homogeneous spline is one piece per tetrahedron:
  - degree 2: `X ↦ X·B_f X` with `B_f` symmetric (`Q2`);
  - degree 3: `X ↦ T_f(X,X,X)` with `T_f` a symmetric coefficient tensor (`K3`, `tri`).
- **The C¹ condition** (`Spl2`, `Spl3`). Across each of the 30 interior faces (the cone over edge `e`, between tetrahedra `FK e` and `FL e`), the difference of the two pieces and its gradient vanish on the face plane `span{v_i, v_j}`.
  - `quad_deriv` and `cub_deriv` prove the gradients used (`2BX`, `grad3`) are the derivatives along every line.
  - "Agree to first order on the shared triangle" is equivalent to "on its plane", because these are polynomials.
- **Degree 2.** `Spl2 c ≃ₗ Sys1 c`, the solutions of the gradient system (1).
  - The map sends a spline to its vertex gradients `g_i = B_f v_i`. These are well defined around each vertex (`link`, decided).
  - The inverse builds each `B_f` from its values on the face basis (`build2`).
  - `dim Sys1 = 36 − rank` (1), and the rank is `30 − 3`: the row dependencies (`ker Agrad.dualMap`) are linearly equivalent to `IcoConjugate.SolC c`, which has dimension 3 (`depEquiv`, `finrank_solC`).
- **Degree 3.** `Spl3 c ≃ₗ Sys3 c`, the kernel of the 30 cubic edge functionals.
  - The map sends `T ↦ (g, t)` with `g_i = T_f(v_i, v_i, −)` and `t_f = T_f(v_a, v_b, v_d)`. The edge equations hold by `E_trilinear`.
  - The inverse (`build3`) is the unique symmetric tensor with the ten prescribed basis values (change of basis `recon`).
  - Gluing across face `ijl` uses the edge equation `E_e = 0`.
  - `dim Sys3 = 56 − 30`, because the functionals are independent (`cubic_independent`, through the dual map).
- **Negative control.** Dropping the gradient half of the C¹ condition from `Spl2` breaks the proof (7 errors). So the hypothesis is genuinely used.

## The Cramer step (`IcoCubic.lean`)

```lean
theorem IcoCubic.cubic_independent (c : Fin 3 → ℝ)
    (hc : c ∈ interior (convexHull ℝ (Set.range p))) (lam : Fin 30 → ℝ)
    (hlam : ∀ g t, ∑ e, lam e * E c e g t = 0) : lam = 0
theorem IcoCubic.alpha_eq : cA c e = MU e * H c (ei e) / D c e      -- C_i = μ_e H_i
theorem IcoCubic.beta_eq  : cB c e = MU e * H c (ej e) / D c e      -- C_j = μ_e H_j, same μ_e
theorem IcoCubic.E_trilinear : ℓ (v_l) − t_{f'} = E c e g t          -- for ℓ = T_f(v_i, v_j, −)
```

- **The unknowns.** `g : Fin 12 → ℝ³` (`g_i = T(v_i, v_i, −)`) and `t : Fin 20 → ℝ` (`t_f = T_f(v_i, v_j, v_k)`).
- **The edge functional.** Edge `e = ij`, with faces `f = ijk` and `f′ = ijl` from the table `ET`, `FK`, `FL`, has functional `E c e g t = α (g_i·v_j) + β (g_j·v_i) + γ t_f − t_{f′}`. Here `(α, β, γ)` are the Cramer coordinates of `v_l` in the basis `v_i, v_j, v_k`.
  - `coords` proves `α v_i + β v_j + γ v_k = v_l` (`cramer3`).
  - `E_trilinear` proves `E` is `ℓ(v_l) − t_{f′}` for any linear `ℓ` with `ℓ v_i = g_i·v_j`, `ℓ v_j = g_j·v_i`, `ℓ v_k = t_f`.
- **The Cramer step.**
  - `det(v_l, v_j, v_k) = μ_e H_i` and `det(v_i, v_l, v_k) = μ_e H_j`, with **one** constant `μ_e = ±2` for both endpoints (`mu_spec`, decided). This is the supplement's "the two coefficients have the same sign".
  - `det(v_a, v_b, v_d) ≠ 0` for every face at interior `c` (`tri_ne`). The face-plane values are decided over `ℤ[φ]`, and strictness comes from `lt_of_mem_interior`.
- **Main theorem.** `cubic_independent`: no nonzero row dependency. So rank 30, `dim 𝒮₃ = 26`, `rank D₃ = 74`. The proof follows the supplement:
  - the `g`-coefficients give `H_i ∑ u_e v_other = 0` with `u_e = λ_e μ_e / D_e`;
  - off `Z`, this gives `∑ u_e p_other = 0`;
  - `exceptional_set` supplies `F`, and those equations are `M_F u′ = 0`, so `fixed27_injective` gives `u′ = 0`;
  - the `t`-coefficients kill the edges of `F`.
- **Bridge to `M_F`.** The index bridge is decided for all 20 faces (`bridge_spec`).
- **Negative control.** Requiring `det(v_i, v_l, v_k) = −μ_e·H_j` (opposite sign at the second endpoint) is decided false.

## The conjugate-icosahedron step (`IcoConjugate.lean`)

```lean
theorem IcoConjugate.finrank_solC (c : Fin 3 → ℝ)
    (hc : c ∈ interior (convexHull ℝ (Set.range p))) : finrank ℝ (SolC c) = 3
theorem IcoConjugate.solC_eq (c) (hc) : SolC c = Sol
theorem IcoConjugate.sol_eq_range : Sol = LinearMap.range L      -- L x i j = x · (p'_i × p'_j) on edges
theorem IcoConjugate.finrank_sol : finrank ℝ Sol = 3
```

- **The spaces.**
  - `SolC c` is the space of row dependencies of the gradient system (1), `g_i · v_j = g_j · v_i` with `v_i = p_i − c`. It consists of antisymmetric weights `w` supported on the 30 edges, with `∑_j w_ij (p_j − c) = 0` at each vertex.
  - `Sol` is the same space with the fixed equations `∑_j w_ij p_j = 0`.
- **`solC_eq`** is the supplement's reduction from `SolC c` to `Sol`. It sets `s_i = ∑_j w_ij` and shows `H_i s_i = 0`, `∑ s_i = 0` and `∑ s_i p_i = 0`, then applies `exceptional_support`.
- **`sol_eq_range`** has two directions.
  - *Existence.* It uses the conjugate identity `∑_{j∼i} p_j p'_jᵀ = −p_i p'_iᵀ` (`local_Z`), decided over `ℤ[φ]`. `p'` is the same integer data evaluated at `ψ = 1 − φ`, so mixed products stay in `ℤ[φ]`.
  - `skw_form` shows that `x · (p'_i × p'_j) = p'_j · A p'_i` with `A = skw x` skew, which is the supplement's parametrisation.
  - *Completeness.* Solve for `x` on the three edges of face (0,1,2); the 3 × 3 system has determinant `≠ 0`, decided over `ℤ[ψ]`. Then propagate vanishing over all 12 vertices by `clear`: a dependency vanishing on two edges of a face at `i` vanishes at `i`, because any three neighbours are independent (`three_rest`).
  - The supplement instead propagates the skew matrix `A` across the dual graph; the two propagations are equivalent.
- **Conclusion.** `finrank_solC` says that at every interior centre, (1) has exactly 3 independent row dependencies, so its 30 equations have rank 27.
- **Negative control.** The same local identity *without* conjugation (`p_j p_jᵀ`) is decided false.

## The exceptional-set lemma (`IcoExceptional.lean`)

```lean
theorem IcoExceptional.exceptional_set (c : Fin 3 → ℝ)
    (hc : c ∈ interior (convexHull ℝ (Set.range p))) :
    ∃ F ∈ faces, ∀ i, p i ⬝ᵥ c = φ → inF F i = true
theorem IcoExceptional.face_det_ne_zero : ∀ F ∈ faces, (Matrix.of ![p F.1, p F.2.1, p F.2.2]).det ≠ 0
theorem IcoExceptional.exceptional_support (c) (hc) (s : Fin 12 → ℝ)
    (hs : ∀ i, s i ≠ 0 → p i ⬝ᵥ c = φ) (hsum : ∑ i, s i • p i = 0) : s = 0
```

- **The hypothesis.** It is Mathlib's topological interior of the convex hull of the 12 real vertices. `p i ⬝ᵥ c = φ` is `H_i = 0`.
- **How it is used.** `exceptional_support` is the form both supplement proofs use: in §2 to kill `s_i`, in §3 to obtain `Σ_j u_ij p_j = 0` off `Z`.
- **Proof steps.**
  - `lt_of_mem_interior`: a nonzero functional ≤ M on the vertices is < M at an interior point. This uses `convexHull_min` and a ball around `c`.
  - `adj_of_exceptional`: two exceptional vertices are adjacent. The case `p_i·p_j = −φ` uses the functional `p_i + p_j`, which is bounded by 2φ on all vertices. The antipodal case uses `p_j = −p_i`.
  - Finite facts decided by `decide +kernel`: all dot products, symmetry, antipodes, the bound for `p_i + p_j`, cliques of size 1–3 lying in faces, no K₄, and 3 × 3 face determinants over `ℤ[φ]` being nonzero.
- **Negative control.** Weakening `clique3` (dropping the j–k adjacency hypothesis) makes `decide` fail.

## The fixed-determinant lemma (`IcoFixed27.lean`)

`IcoFixed27.lean` proves the only numerical lemma of the all-centres supplement
(`../supplement/Icosahedral-star.md` §3, eq. (5)), for **all 20 faces**:

```lean
theorem IcoFixed27.fixed27_det_ne_zero : ∀ F ∈ faces, (MF F φ).det ≠ 0       -- φ = Real.goldenRatio
theorem IcoFixed27.fixed27_injective (F) (hF : F ∈ faces) (u : Fin 27 → ℝ) (h : MF F φ *ᵥ u = 0) : u = 0
```

## What is defined, and what a reader must check

| Definition | What it encodes |
|---|---|
| `PZ`, `P` | The vertex coordinates: cyclic left shifts of `(0, s, tφ)`, `(s, t)` in the order `(-1,-1), (-1,1), (1,-1), (1,1)`. This is the supplement's (and `check.py`'s) order |
| `edges` | Computed: pairs `i < j` with `p_i · p_j = φ`. `edges_spec` proves this matches the real dot product |
| `faces`, `colsF`, `rowsF` | Computed triangles; the edges not inside `F`; the vertices not in `F`, in lexicographic order |
| `MF F φ` | Eq. (5): entry `(p_k)_a` if `i = j`, `(p_j)_a` if `i = k`, else `0` |
| `shape` | Checks there are 30 edges, 20 faces, and that each `M_F` is 9·3 × 27 |

## Proof

1. **The matrix commutes with ring maps.** `MF` is defined over any commutative ring, so it commutes with ring homomorphisms (`MF_map`).
2. **One polynomial gives both determinants.** Let `D = det M_F(X)` in `ℤ[X]`. Then the real determinant is `D(φ)`, and the mod-11 determinant is `D(4)` (in `ZMod 11`, `4² = 4 + 1`).
3. **Certificate mod 11.** An explicit inverse `N_F` with `N_F · M_F(4) = 1` is checked by `decide +kernel`. Hence `D(4) ≠ 0`.
4. **Transfer to ℝ** (`eval_ne_zero_of_mod11`).
   - Divide `D` by the monic `X² − X − 1`; the remainder is `r₁X + r₀`.
   - At `φ`, `D(φ) = r₁φ + r₀`.
   - If `D(φ) = 0`, the irrationality of `φ` (`Real.goldenRatio_irrational`) forces `r₁ = r₀ = 0`.
   - Since `4² − 4 − 1 = 11 ≡ 0`, `X² − X − 1` also vanishes at `4` mod 11, so `D(4) = r₁·4 + r₀ = 0`. That contradicts step 3.

The certificates `A_F, N_F` (`gen_fixed27.py`) are untrusted data. Lean checks `M_F(4) = A_F` and `N_F A_F = 1` itself.

## Checking

```sh
lake exe cache get   # Mathlib build cache
lake build           # about 2.5 min on top of the cache
```

The generated files are committed. To regenerate them and check that they are unchanged:

```sh
python3 gen_fixed27.py > part && cat IcoFixed27_head.lean part | cmp - IcoFixed27.lean && rm part
cp IcoCubic.lean /tmp/old.lean && python3 gen_cubic.py && cmp IcoCubic.lean /tmp/old.lean
```

`IcoFixed27.lean` is regenerated by concatenating `IcoFixed27_head.lean` with the output of `gen_fixed27.py`.

- **Axioms.** All files end with `#guard_msgs` on `#print axioms` (`fixed27_det_ne_zero`, `exceptional_support`, `finrank_solC`, `cubic_independent`, `finrank_Spl2`, `finrank_Spl3`, `finrank_S1le2`, `finrank_S1le3`), which must show exactly `[propext, Classical.choice, Quot.sound]`. There is no `sorryAx` and no `native_decide` (`Lean.ofReduceBool`).
- **Toolchain.** Lean v4.36.0 and the repo's Mathlib pin.
- **Negative controls** (run 14 Dec 2026). Changing one entry of `N₀`, or one entry of `A₀`, makes `decide` fail with "proved that the proposition … is false".

## Scope

For every interior centre, `dim S¹₂(Δ_c) = 13` and `dim S¹₃(Δ_c) = 39` are Lean-verified. Not formalised:
- the identification of polynomials of degree ≤ 3 with their `(a, L, B, T)` coefficient form (standard linear algebra);
- the analytic statement that a piecewise polynomial is C¹ iff adjacent pieces agree to first order on shared faces. That is the definition used;
- the propagation to all degrees (§4).

The propagation to all degrees is supported by exact Singular ranks of D₄ (129) and D₅ (195) at four centres, which match the predicted values (`computations/rank_d4_pts.*`, `rank_d5_pts.*`).
