import Mathlib
import IcoCommon
import IcoExceptional

/-!
# The conjugate-icosahedron step: exactly three row dependencies

All-centres supplement (`../supplement/Icosahedral-star.md`), §2, "Completeness without symbolic
minors". The gradient system (1) for homogeneous quadratic splines is
`g_i · v_j = g_j · v_i` on the 30 edges, `v_i = p_i - c`. A **row dependency** is an
antisymmetric edge weight `w` (`w_ij = -w_ji`, supported on edges) with
`∑_{j ∼ i} w_ij v_j = 0` at every vertex. Here `SolC c` is the space of these.

Main results:
* `solC_eq`: for `c` in the interior of the icosahedron, `SolC c = Sol`. Here `Sol` is the
  space of antisymmetric edge weights with the **fixed** equations `∑_{j ∼ i} w_ij p_j = 0`.
  The proof uses `IcoExceptional.exceptional_support`.
* `sol_eq_range`: `Sol` is exactly the set of `w^x`, `w^x_ij = x · (p'_i × p'_j)` on edges,
  for `x ∈ ℝ³`. Here `p'` is the **Galois-conjugate icosahedron** (`φ ↦ ψ = 1 - φ`).
  Equivalently `w_ij = p'_j · A p'_i` with `A = skw x` skew (`skw_form`), as in the supplement.
* `finrank_solC`: `dim SolC c = 3` for every interior `c`. So (1) has exactly three independent
  row dependencies, and its 30 equations have rank 27.

Proof outline:
* **Existence.** This is the conjugate identity `∑_{j ∼ i} p_j p'_jᵀ = -p_i p'_iᵀ` (`local_Z`,
  decided over `ℤ[φ]`; mixed products stay in `ℤ[φ]` because `ψ = 1 - φ`).
* **Completeness.** Match `w` on the three edges of face `(0,1,2)` (a 3 × 3 system whose
  determinant is nonzero over `ℤ[ψ]`). Then propagate vanishing face by face (`clear`):
  a dependency that vanishes on two edges of a face at `i` vanishes at `i`, because any three
  neighbours of `i` are linearly independent. This is the fact the supplement uses for its local
  two-dimensional count.
  The supplement propagates the matrix `A` across the dual graph instead; the two
  propagations are equivalent.
-/

open Matrix Ico IcoExceptional Module
open scoped goldenRatio

namespace IcoConjugate

/-! ## Adjacency, the conjugate icosahedron, and `ℤ[φ]` bookkeeping -/

/-- The conjugate vertex `p'_i`: the same integer pairs evaluated at `ψ = 1 - φ`. -/
noncomputable abbrev q (i : Fin 12) : Fin 3 → ℝ := P ψ i

def adj (i j : Fin 12) : Prop := dotZ i j = (0, 1)

instance : DecidableRel adj := fun i j => inferInstanceAs (Decidable (dotZ i j = (0, 1)))

lemma adj_symm {i j : Fin 12} (h : adj i j) : adj j i := by
  unfold adj at *; rw [dot_symm j i]; exact h

lemma dot_adj {i j : Fin 12} (h : adj i j) : p i ⬝ᵥ p j = φ := by
  rw [dot_eq]; unfold adj at h; rw [h]; simp [ev]

/-- `ev θ` as an additive map. -/
def evHom (θ : ℝ) : ℤ × ℤ →+ ℝ where
  toFun := ev θ
  map_zero' := by simp [ev]
  map_add' x y := by simp only [ev, Prod.fst_add, Prod.snd_add]; push_cast; ring

lemma ev_neg (θ : ℝ) (x : Zφ) : ev θ (-x) = -ev θ x := by
  simp only [ev, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

/-- Mixed product `(a + bφ)(c + dψ)` in `ℤ[φ]`, using `ψ = 1 - φ`, `φ² = φ + 1`. -/
def mulC (x y : Zφ) : Zφ := (x.1 * y.1 - x.2 * y.2 + x.1 * y.2, x.2 * y.1 - x.1 * y.2)

lemma ev_mulC (x y : Zφ) : ev φ x * ev ψ y = ev φ (mulC x y) := by
  have hψ : ψ = 1 - φ := by linarith [Real.goldenRatio_add_goldenConj]
  have h2 := Real.goldenRatio_sq
  rw [hψ]
  simp only [ev, mulC]; push_cast
  linear_combination (-(x.2 : ℝ) * y.2) * h2

/-- `a + bψ = 0` only for `a = b = 0`. -/
lemma evψ_eq_zero (x : Zφ) (h : ev ψ x = 0) : x = (0, 0) := by
  have hψ : ψ = 1 - φ := by linarith [Real.goldenRatio_add_goldenConj]
  obtain ⟨h1, h2⟩ := ev_eq_zero (a := x.1 + x.2) (b := -x.2) (by
    simp only [ev, hψ] at h; push_cast; linarith)
  exact Prod.ext (by simp; omega) (by simp; omega)

/-! ## The conjugate identity -/

/-- `∑_{j ∼ i} p_j p'_jᵀ = -p_i p'_iᵀ`, entrywise over `ℤ[φ]`. -/
lemma local_Z : ∀ i : Fin 12, ∀ a b : Fin 3,
    ∑ j : Fin 12, (if adj i j then mulC (PZ j a) (PZ j b) else 0) = -mulC (PZ i a) (PZ i b) := by
  decide +kernel

lemma local_id (i : Fin 12) (a b : Fin 3) :
    ∑ j, (if adj i j then p j a * q j b else 0) = -(p i a * q i b) := by
  have hpt : ∀ j, (if adj i j then p j a * q j b else 0) =
      evHom φ (if adj i j then mulC (PZ j a) (PZ j b) else 0) := by
    intro j
    split_ifs
    · exact ev_mulC _ _
    · exact (map_zero (evHom φ)).symm
  rw [Finset.sum_congr rfl (fun j _ => hpt j), ← map_sum, local_Z, map_neg]
  show -(ev φ (mulC _ _)) = _
  rw [← ev_mulC]
  rfl

/-- Vector form: `∑_{j ∼ i} (p'_j · u) p_j = -(p'_i · u) p_i`. -/
lemma local_vec (i : Fin 12) (u : Fin 3 → ℝ) :
    ∑ j, (if adj i j then q j ⬝ᵥ u else 0) • p j = -((q i ⬝ᵥ u) • p i) := by
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, dotProduct]
  have h : ∀ j, (if adj i j then ∑ b, q j b * u b else 0) * p j a =
      ∑ b, u b * (if adj i j then p j a * q j b else 0) := by
    intro j
    split_ifs
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
    · simp
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, local_id]
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

/-! ## The three dependencies `w^x` -/

/-- Cross product. -/
def cr (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- The skew matrix of `x` (`skw x *ᵥ v = x × v`). -/
def skw (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, -x 2, x 1; x 2, 0, -x 0; -x 1, x 0, 0]

lemma skw_skew (x : Fin 3 → ℝ) : (skw x)ᵀ = -skw x := by
  ext r s; fin_cases r <;> fin_cases s <;> simp [skw]

/-- The supplement's form: `x · (u × v) = v · A u` with `A = skw x` skew. -/
lemma skw_form (x u v : Fin 3 → ℝ) : x ⬝ᵥ cr u v = v ⬝ᵥ (skw x *ᵥ u) := by
  simp [skw, cr, dotProduct, mulVec, Fin.sum_univ_three]; ring

lemma cr_self (u : Fin 3 → ℝ) (x : Fin 3 → ℝ) : x ⬝ᵥ cr u u = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]; ring

lemma cr_anti (u v x : Fin 3 → ℝ) : x ⬝ᵥ cr u v = -(x ⬝ᵥ cr v u) := by
  simp [cr, dotProduct, Fin.sum_univ_three]; ring

/-- `x ↦ w^x`, `w^x_ij = x · (p'_i × p'_j)` on edges, `0` off edges. -/
noncomputable def L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 12 → Fin 12 → ℝ) where
  toFun x := fun i j => if adj i j then x ⬝ᵥ cr (q i) (q j) else 0
  map_add' x y := by funext i j; by_cases h : adj i j <;> simp [h, add_dotProduct]
  map_smul' c x := by funext i j; by_cases h : adj i j <;> simp [h, smul_dotProduct]

lemma L_apply (x : Fin 3 → ℝ) (i j : Fin 12) :
    L x i j = if adj i j then x ⬝ᵥ cr (q i) (q j) else 0 := rfl

/-! ## The dependency spaces -/

/-- Antisymmetric edge weights with the fixed equations `∑_{j ∼ i} w_ij p_j = 0`. -/
def Sol : Submodule ℝ (Fin 12 → Fin 12 → ℝ) where
  carrier := {w | (∀ i j, w i j = -w j i) ∧ (∀ i j, ¬ adj i j → w i j = 0) ∧
    ∀ i, ∑ j, w i j • p j = 0}
  add_mem' := by
    rintro w v ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
    refine ⟨fun i j => ?_, fun i j h => ?_, fun i => ?_⟩
    · simp only [Pi.add_apply, h1 i j, g1 i j]; ring
    · simp [h2 i j h, g2 i j h]
    · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, h3 i, g3 i, add_zero]
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ _ => rfl, fun _ => by simp⟩
  smul_mem' := by
    rintro c w ⟨h1, h2, h3⟩
    refine ⟨fun i j => ?_, fun i j h => ?_, fun i => ?_⟩
    · simp [h1 i j]
    · simp [h2 i j h]
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, h3 i, smul_zero]

/-- The row dependencies of the gradient system (1) at centre `c`. -/
def SolC (c : Fin 3 → ℝ) : Submodule ℝ (Fin 12 → Fin 12 → ℝ) where
  carrier := {w | (∀ i j, w i j = -w j i) ∧ (∀ i j, ¬ adj i j → w i j = 0) ∧
    ∀ i, ∑ j, w i j • (p j - c) = 0}
  add_mem' := by
    rintro w v ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
    refine ⟨fun i j => ?_, fun i j h => ?_, fun i => ?_⟩
    · simp only [Pi.add_apply, h1 i j, g1 i j]; ring
    · simp [h2 i j h, g2 i j h]
    · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, h3 i, g3 i, add_zero]
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ _ => rfl, fun _ => by simp⟩
  smul_mem' := by
    rintro c' w ⟨h1, h2, h3⟩
    refine ⟨fun i j => ?_, fun i j h => ?_, fun i => ?_⟩
    · simp [h1 i j]
    · simp [h2 i j h]
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, h3 i, smul_zero]

/-- **Existence**: every `w^x` is a dependency. -/
lemma L_mem (x : Fin 3 → ℝ) : L x ∈ Sol := by
  refine ⟨fun i j => ?_, fun i j h => by simp [L_apply, h], fun i => ?_⟩
  · simp only [L_apply]
    by_cases h : adj i j
    · simp only [h, adj_symm h, ↓reduceIte]
      exact cr_anti _ _ _
    · have h' : ¬ adj j i := fun h' => h (adj_symm h')
      simp [h, h']
  · have h : ∀ j, L x i j = if adj i j then q j ⬝ᵥ (skw x *ᵥ q i) else 0 := fun j => by
      rw [L_apply, skw_form]
    simp_rw [h]
    rw [local_vec, ← skw_form, cr_self, zero_smul, neg_zero]

/-! ## Finite facts, decided over `ℤ[φ]` -/

/-- Any three neighbours of `i` other than a face pair `j₁, j₂` are independent, and they are all
the remaining neighbours. -/
lemma three_rest : ∀ i j1 j2 : Fin 12, adj i j1 → adj i j2 → adj j1 j2 →
    ∃ k1 k2 k3 : Fin 12, k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3 ∧ detZ k1 k2 k3 ≠ (0, 0) ∧
      ∀ j, adj i j → j = j1 ∨ j = j2 ∨ j = k1 ∨ j = k2 ∨ j = k3 := by
  decide +kernel

/-- Cross product over `ℤ[φ]`. -/
def crZ (u v : Fin 3 → Zφ) : Fin 3 → Zφ :=
  ![addZ (mulZ (u 1) (v 2)) (negZ (mulZ (u 2) (v 1))),
    addZ (mulZ (u 2) (v 0)) (negZ (mulZ (u 0) (v 2))),
    addZ (mulZ (u 0) (v 1)) (negZ (mulZ (u 1) (v 0)))]

/-- 3 × 3 determinant over `ℤ[φ]` (rule of Sarrus). -/
def det3Z (M : Fin 3 → Fin 3 → Zφ) : Zφ :=
  let m := fun x y z => mulZ (mulZ x y) z
  addZ (addZ (addZ (addZ (addZ
    (m (M 0 0) (M 1 1) (M 2 2)) (negZ (m (M 0 0) (M 1 2) (M 2 1))))
    (negZ (m (M 0 1) (M 1 0) (M 2 2)))) (m (M 0 1) (M 1 2) (M 2 0)))
    (m (M 0 2) (M 1 0) (M 2 1))) (negZ (m (M 0 2) (M 1 1) (M 2 0)))

lemma ev_negZ' (θ : ℝ) (x : Zφ) : ev θ (negZ x) = -ev θ x := by
  simp only [ev, negZ]; push_cast; ring

lemma det3_ev {θ : ℝ} (hθ : θ ^ 2 = θ + 1) (M : Fin 3 → Fin 3 → Zφ) :
    (Matrix.of fun r s => ev θ (M r s)).det = ev θ (det3Z M) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, det3Z, ev_addZ, ev_negZ', ev_mulZ hθ]
  ring

/-- The rows of `K` over `ℤ[φ]`: `p'_0 × p'_1`, `p'_0 × p'_2`, `p'_1 × p'_2`. -/
def KZ : Fin 3 → Fin 3 → Zφ :=
  ![crZ (PZ 0) (PZ 1), crZ (PZ 0) (PZ 2), crZ (PZ 1) (PZ 2)]

lemma KZ_det : det3Z KZ ≠ (0, 0) := by decide +kernel

/-! ## Completeness -/

/-- The 3 × 3 system on the edges of face `(0,1,2)`. -/
noncomputable def K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![cr (q 0) (q 1), cr (q 0) (q 2), cr (q 1) (q 2)]

lemma K_eq : K = Matrix.of fun r s => ev ψ (KZ r s) := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [K, KZ, cr, crZ, q, P, ev_addZ, ev_negZ', ev_mulZ Real.goldenConj_sq] <;> ring

lemma K_det : K.det ≠ 0 := by
  rw [K_eq, det3_ev Real.goldenConj_sq]
  exact fun h => KZ_det (evψ_eq_zero _ h)

lemma L_face (x : Fin 3 → ℝ) : L x 0 1 = (K *ᵥ x) 0 ∧ L x 0 2 = (K *ᵥ x) 1 ∧ L x 1 2 = (K *ᵥ x) 2 := by
  have h01 : adj 0 1 := by decide
  have h02 : adj 0 2 := by decide
  have h12 : adj 1 2 := by decide
  simp only [L_apply, h01, h02, h12, ↓reduceIte, K, mulVec, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact ⟨dotProduct_comm _ _, dotProduct_comm _ _, dotProduct_comm _ _⟩

/-- Three independent vertices: weights supported on them with `∑ v_j p_j = 0` vanish. -/
lemma indep3 {k1 k2 k3 : Fin 12} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (hdet : detZ k1 k2 k3 ≠ (0, 0)) (v : Fin 12 → ℝ)
    (hv : ∀ j, j ≠ k1 → j ≠ k2 → j ≠ k3 → v j = 0) (hs : ∑ j, v j • p j = 0) : ∀ j, v j = 0 := by
  classical
  have hdetR : (Matrix.of ![p k1, p k2, p k3]).det ≠ 0 := by
    rw [det_eq]
    intro h0
    obtain ⟨e1, e2⟩ := ev_eq_zero (a := (detZ k1 k2 k3).1) (b := (detZ k1 k2 k3).2)
      (by simpa [ev] using h0)
    exact hdet (Prod.ext e1 e2)
  have hsum3 : v k1 • p k1 + v k2 • p k2 + v k3 • p k3 = 0 := by
    rw [← hs, ← Finset.sum_subset (Finset.subset_univ {k1, k2, k3})]
    · rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [hv x hx.1 hx.2.1 hx.2.2, zero_smul]
  have hvec : ![v k1, v k2, v k3] ᵥ* Matrix.of ![p k1, p k2, p k3] = 0 := by
    rw [vecMul_eq_sum, Fin.sum_univ_three]
    exact hsum3
  have h0 := eq_zero_of_vecMul_eq_zero hdetR hvec
  have e1 := congrFun h0 0
  have e2 := congrFun h0 1
  have e3 := congrFun h0 2
  simp at e1 e2 e3
  intro j
  by_cases a1 : j = k1
  · rw [a1]; exact e1
  by_cases a2 : j = k2
  · rw [a2]; exact e2
  by_cases a3 : j = k3
  · rw [a3]; exact e3
  exact hv j a1 a2 a3

/-- **Propagation**: a dependency vanishing on two edges of a face at `i` vanishes at `i`. -/
lemma clear {d : Fin 12 → Fin 12 → ℝ} (hd : d ∈ Sol) {i j1 j2 : Fin 12} (h1 : adj i j1)
    (h2 : adj i j2) (h12 : adj j1 j2) (z1 : d i j1 = 0) (z2 : d i j2 = 0) : ∀ j, d i j = 0 := by
  obtain ⟨k1, k2, k3, a12, a13, a23, hdet, hcov⟩ := three_rest i j1 j2 h1 h2 h12
  refine indep3 a12 a13 a23 hdet (fun j => d i j) (fun j n1 n2 n3 => ?_) (hd.2.2 i)
  by_cases ha : adj i j
  · rcases hcov j ha with e | e | e | e | e
    · rw [e]; exact z1
    · rw [e]; exact z2
    · exact absurd e n1
    · exact absurd e n2
    · exact absurd e n3
  · exact hd.2.1 i j ha

lemma back {d : Fin 12 → Fin 12 → ℝ} (hd : d ∈ Sol) {i j : Fin 12} (h : ∀ k, d i k = 0) :
    d j i = 0 := by
  rw [hd.1 j i, h j, neg_zero]

/-- **Completeness**: every dependency is some `w^x`. -/
theorem sol_eq_range : Sol = LinearMap.range L := by
  apply le_antisymm
  · intro w hw
    have hK : IsUnit K.det := isUnit_iff_ne_zero.mpr K_det
    set x := K⁻¹ *ᵥ ![w 0 1, w 0 2, w 1 2] with hx
    have hKx : K *ᵥ x = ![w 0 1, w 0 2, w 1 2] := by
      rw [hx, mulVec_mulVec, mul_nonsing_inv _ hK, one_mulVec]
    refine ⟨x, ?_⟩
    set d := w - L x with hd_def
    have hd : d ∈ Sol := Sol.sub_mem hw (L_mem x)
    obtain ⟨f01, f02, f12⟩ := L_face x
    have z01 : d 0 1 = 0 := by
      simp only [hd_def, Pi.sub_apply, f01, hKx]; simp
    have z02 : d 0 2 = 0 := by
      simp only [hd_def, Pi.sub_apply, f02, hKx]; simp
    have z12 : d 1 2 = 0 := by
      simp only [hd_def, Pi.sub_apply, f12, hKx]; simp
    have c0 := clear hd (i := 0) (j1 := 1) (j2 := 2) (by decide) (by decide) (by decide) z01 z02
    have c1 := clear hd (i := 1) (j1 := 0) (j2 := 2) (by decide) (by decide) (by decide)
      (back hd c0) z12
    have c2 := clear hd (i := 2) (j1 := 0) (j2 := 1) (by decide) (by decide) (by decide)
      (back hd c0) (back hd c1)
    have c6 := clear hd (i := 6) (j1 := 0) (j2 := 2) (by decide) (by decide) (by decide)
      (back hd c0) (back hd c2)
    have c4 := clear hd (i := 4) (j1 := 2) (j2 := 6) (by decide) (by decide) (by decide)
      (back hd c2) (back hd c6)
    have c5 := clear hd (i := 5) (j1 := 0) (j2 := 6) (by decide) (by decide) (by decide)
      (back hd c0) (back hd c6)
    have c7 := clear hd (i := 7) (j1 := 0) (j2 := 1) (by decide) (by decide) (by decide)
      (back hd c0) (back hd c1)
    have c3 := clear hd (i := 3) (j1 := 1) (j2 := 7) (by decide) (by decide) (by decide)
      (back hd c1) (back hd c7)
    have c8 := clear hd (i := 8) (j1 := 1) (j2 := 2) (by decide) (by decide) (by decide)
      (back hd c1) (back hd c2)
    have c9 := clear hd (i := 9) (j1 := 4) (j2 := 8) (by decide) (by decide) (by decide)
      (back hd c4) (back hd c8)
    have c10 := clear hd (i := 10) (j1 := 4) (j2 := 6) (by decide) (by decide) (by decide)
      (back hd c4) (back hd c6)
    have c11 := clear hd (i := 11) (j1 := 5) (j2 := 7) (by decide) (by decide) (by decide)
      (back hd c5) (back hd c7)
    have hall : ∀ i j, d i j = 0 := by
      intro i
      fin_cases i
      exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
    have : d = 0 := funext fun i => funext fun j => hall i j
    exact (sub_eq_zero.mp this).symm
  · rintro _ ⟨x, rfl⟩
    exact L_mem x

lemma L_injective : Function.Injective L := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨f01, f02, f12⟩ := L_face x
  have hKx : K *ᵥ x = 0 := by
    funext r
    fin_cases r
    · simp [← f01, hx]
    · simp [← f02, hx]
    · simp [← f12, hx]
  exact eq_zero_of_mulVec_eq_zero K_det hKx

theorem finrank_sol : finrank ℝ Sol = 3 := by
  rw [sol_eq_range, LinearMap.finrank_range_of_inj L_injective, Module.finrank_fin_fun]

/-! ## Independence of the centre -/

lemma dot_sum (i : Fin 12) (w : Fin 12 → Fin 12 → ℝ) (h2 : ∀ i j, ¬ adj i j → w i j = 0) :
    p i ⬝ᵥ ∑ j, w i j • p j = (∑ j, w i j) * φ := by
  rw [dotProduct_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, smul_eq_mul]
  by_cases ha : adj i j
  · rw [dot_adj ha]
  · rw [h2 i j ha]; ring

/-- **Centre independence**: at every interior centre the dependencies of (1) are the fixed
solutions. -/
theorem solC_eq (c : Fin 3 → ℝ) (hc : c ∈ interior (convexHull ℝ (Set.range p))) :
    SolC c = Sol := by
  ext w
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    set s : Fin 12 → ℝ := fun i => ∑ j, w i j with hs_def
    have E1 : ∀ i, ∑ j, w i j • p j = s i • c := by
      intro i
      have := h3 i
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at this
      exact sub_eq_zero.mp this
    have E2 : ∀ i, s i ≠ 0 → p i ⬝ᵥ c = φ := by
      intro i hs
      have h := congrArg (p i ⬝ᵥ ·) (E1 i)
      simp only [dot_sum i w h2, dotProduct_smul, smul_eq_mul] at h
      exact (mul_left_cancel₀ hs h).symm
    have hcol : ∀ j, ∑ i, w i j = -s j := fun j => by
      rw [Finset.sum_congr rfl fun i _ => h1 i j, Finset.sum_neg_distrib]
    have hT : ∑ i, s i = 0 := by
      have : ∑ i, s i = -∑ i, s i := by
        calc ∑ i, s i = ∑ i, ∑ j, w i j := rfl
          _ = ∑ j, ∑ i, w i j := Finset.sum_comm
          _ = ∑ j, -s j := Finset.sum_congr rfl fun j _ => hcol j
          _ = -∑ i, s i := by rw [Finset.sum_neg_distrib]
      linarith
    have E3 : ∑ i, s i • p i = 0 := by
      have h : ∑ i, ∑ j, w i j • p j = ∑ i, s i • c := Finset.sum_congr rfl fun i _ => E1 i
      rw [← Finset.sum_smul, hT, zero_smul, Finset.sum_comm] at h
      simp_rw [← Finset.sum_smul, hcol, neg_smul, Finset.sum_neg_distrib] at h
      exact neg_eq_zero.mp h
    have hs0 := exceptional_support c hc s E2 E3
    intro i
    rw [E1 i, show s i = 0 from congrFun hs0 i, zero_smul]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i => ?_⟩
    have hsi : ∑ j, w i j = 0 := by
      have h := congrArg (p i ⬝ᵥ ·) (h3 i)
      simp only [dot_sum i w h2, dotProduct_zero] at h
      rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h Real.goldenRatio_ne_zero
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h3 i, hsi, zero_smul, sub_zero]

/-- **The conjugate-icosahedron step.** At every interior centre, the gradient system (1) has
exactly three independent row dependencies; its 30 equations have rank 27. -/
theorem finrank_solC (c : Fin 3 → ℝ) (hc : c ∈ interior (convexHull ℝ (Set.range p))) :
    finrank ℝ (SolC c) = 3 := by
  rw [solC_eq c hc, finrank_sol]

/-- info: 'IcoConjugate.finrank_solC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finrank_solC

end IcoConjugate
