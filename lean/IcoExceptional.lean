import Mathlib
import IcoCommon

/-!
# The exceptional-set lemma

All-centres supplement (`../supplement/Icosahedral-star.md`, §1), for the regular icosahedron
`I = conv P`, `P` = the cyclic shifts of `(0, ±1, ±φ)`:

> **Exceptional-set lemma.** For `c ∈ I°`, the set `Z = {i : H_i = 0}`, `H_i = φ - p_i · c`,
> lies in a single triangular face (possibly empty), and the position vectors of a face are
> linearly independent.

Both proofs of the supplement (rank 27 and rank 74) use it in the form `exceptional_support`:
weights `s` supported on `Z` with `∑ s_i p_i = 0` vanish.

* `exceptional_set`: `∃ F ∈ faces, ∀ i, p_i · c = φ → i ∈ F`, for `c` in the **topological
  interior of the convex hull** of the twelve vertices (Mathlib's `interior`, `convexHull`).
* `face_det_ne_zero`: the three position vectors of every face have nonzero determinant.
* `exceptional_support`: the combination used in the supplement.

**Proof (as in the supplement).**
- Antipodes cannot both be exceptional: `p_j = -p_i` gives `p_j · c = -φ`.
- If `p_i · p_j = -φ`, the functional `w = p_i + p_j` takes the value `2φ` at `c` when both are
  exceptional, but `w · p_k ≤ 2φ` at every vertex. A nonzero functional bounded on the
  vertices is strictly below the bound at an interior point (`lt_of_mem_interior`).
- So `Z` is a clique. In the icosahedron every clique lies in a face and there is no
  `K₄`; these are finite facts decided by evaluation.
-/

open Matrix Ico
open scoped goldenRatio

namespace IcoExceptional

/-- The real vertex `p_i`. -/
noncomputable abbrev p (i : Fin 12) : Fin 3 → ℝ := P φ i

lemma dot_eq (i j : Fin 12) : p i ⬝ᵥ p j = ev φ (dotZ i j) := by
  simp only [p, dotProduct, dotZ, ev_addZ, ev_mulZ Real.goldenRatio_sq, P, Fin.sum_univ_three]

/-! ## Finite facts about the icosahedron, decided by evaluation -/

lemma dot_cases : ∀ i j : Fin 12, dotZ i j = (2, 1) ∨ dotZ i j = (0, 1) ∨ dotZ i j = (0, -1) ∨
    dotZ i j = (-2, -1) := by decide +kernel

lemma dot_self_only : ∀ i j : Fin 12, dotZ i j = (2, 1) → i = j := by decide +kernel

lemma dot_self : ∀ i : Fin 12, dotZ i i = (2, 1) := by decide +kernel

lemma dot_symm : ∀ i j : Fin 12, dotZ i j = dotZ j i := by decide +kernel

lemma antipode : ∀ i j : Fin 12, dotZ i j = (-2, -1) → ∀ a, PZ j a = (-(PZ i a).1, -(PZ i a).2) := by
  decide +kernel

lemma sum_cases : ∀ i j k : Fin 12, dotZ i j = (0, -1) →
    addZ (dotZ i k) (dotZ j k) ∈ [(0, 0), (2, 0), (-2, 0), (0, 2), (0, -2)] := by decide +kernel

lemma clique1 : ∀ i : Fin 12, ∃ F ∈ faces, inF F i = true := by
  rw [faces_eq]; decide +kernel

lemma clique2 : ∀ i j : Fin 12, dotZ i j = (0, 1) → ∃ F ∈ faces, inF F i = true ∧ inF F j = true := by
  rw [faces_eq]; decide +kernel

lemma clique3 : ∀ i j k : Fin 12, dotZ i j = (0, 1) → dotZ i k = (0, 1) → dotZ j k = (0, 1) →
    ∃ F ∈ faces, inF F i = true ∧ inF F j = true ∧ inF F k = true := by
  rw [faces_eq]; decide +kernel

lemma no_K4 : ∀ i j k l : Fin 12, dotZ i j = (0, 1) → dotZ i k = (0, 1) → dotZ j k = (0, 1) →
    dotZ i l = (0, 1) → dotZ j l = (0, 1) → dotZ k l = (0, 1) → False := by decide +kernel

lemma faces_distinct : ∀ F ∈ faces, F.1 ≠ F.2.1 ∧ F.1 ≠ F.2.2 ∧ F.2.1 ≠ F.2.2 := by
  rw [faces_eq]; decide +kernel

/-! ## Convexity: a bounded functional is strict at interior points -/

lemma lt_of_mem_interior (c : Fin 3 → ℝ) (hc : c ∈ interior (convexHull ℝ (Set.range p)))
    (w : Fin 3 → ℝ) (hw : w ≠ 0) (M : ℝ) (hM : ∀ k, w ⬝ᵥ p k ≤ M) : w ⬝ᵥ c < M := by
  have hsub : convexHull ℝ (Set.range p) ⊆ {x | w ⬝ᵥ x ≤ M} := by
    apply convexHull_min
    · rintro _ ⟨k, rfl⟩; exact hM k
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at *
      have hM' : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
      linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have hww : 0 < w ⬝ᵥ w := by
    have hnn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun a _ => mul_self_nonneg (w a)
    exact lt_of_le_of_ne hnn (fun h => hw (dotProduct_self_eq_zero.mp h.symm))
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hc
  obtain ⟨ε, hε, hball⟩ := hc
  set t := ε / (2 * (‖w‖ + 1)) with ht_def
  have ht : 0 < t := by positivity
  have hy : c + t • w ∈ Metric.ball c ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
      ht_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg w]
  have := hsub (hball hy)
  simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at this
  nlinarith

/-! ## Exceptional vertices are pairwise adjacent -/

lemma adj_of_exceptional (c : Fin 3 → ℝ) (hc : c ∈ interior (convexHull ℝ (Set.range p)))
    {i j : Fin 12} (hij : i ≠ j) (hi : p i ⬝ᵥ c = φ) (hj : p j ⬝ᵥ c = φ) : dotZ i j = (0, 1) := by
  rcases dot_cases i j with h | h | h | h
  · exact absurd (dot_self_only i j h) hij
  · exact h
  · -- `p_i · p_j = -φ`: the functional `p_i + p_j`
    exfalso
    have hval : ∀ k, (p i + p j) ⬝ᵥ p k = ev φ (addZ (dotZ i k) (dotZ j k)) := fun k => by
      rw [add_dotProduct, dot_eq, dot_eq, ev_addZ]
    have hw : p i + p j ≠ 0 := by
      intro h0
      have h2 := hval i
      rw [h0, zero_dotProduct, dot_self, dot_symm j i, h] at h2
      simp [addZ, ev] at h2
    have hM : ∀ k, (p i + p j) ⬝ᵥ p k ≤ 2 * φ := by
      intro k
      have h1 := Real.one_lt_goldenRatio
      rw [hval k]
      rcases List.mem_cons.mp (sum_cases i j k h) with e | e <;> try rw [e]
      · simp [ev]; linarith
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e | e | e <;> rw [e] <;> simp [ev] <;> linarith
    have := lt_of_mem_interior c hc _ hw _ hM
    rw [add_dotProduct, hi, hj] at this
    linarith
  · -- antipodes
    exfalso
    have hpj : p j = -p i := by
      funext a
      simp only [p, P, antipode i j h a, ev, Pi.neg_apply]
      push_cast; ring
    rw [hpj, neg_dotProduct, hi] at hj
    linarith [Real.goldenRatio_pos]

/-! ## The lemma -/

/-- **Exceptional-set lemma.** For `c` in the interior of the icosahedron, all vertices with
`p_i · c = φ` (i.e. `H_i = 0`) lie in one face. -/
theorem exceptional_set (c : Fin 3 → ℝ) (hc : c ∈ interior (convexHull ℝ (Set.range p))) :
    ∃ F ∈ faces, ∀ i, p i ⬝ᵥ c = φ → inF F i = true := by
  classical
  by_cases h1 : ∃ i, p i ⬝ᵥ c = φ
  swap
  · push Not at h1
    obtain ⟨F, hF, -⟩ := clique1 0
    exact ⟨F, hF, fun i hi => absurd hi (h1 i)⟩
  obtain ⟨i, hi⟩ := h1
  by_cases h2 : ∃ j, j ≠ i ∧ p j ⬝ᵥ c = φ
  swap
  · push Not at h2
    obtain ⟨F, hF, hiF⟩ := clique1 i
    refine ⟨F, hF, fun l hl => ?_⟩
    by_cases hli : l = i
    · subst hli; exact hiF
    · exact absurd hl (h2 l hli)
  obtain ⟨j, hji, hj⟩ := h2
  have hij := adj_of_exceptional c hc (Ne.symm hji) hi hj
  by_cases h3 : ∃ k, k ≠ i ∧ k ≠ j ∧ p k ⬝ᵥ c = φ
  swap
  · push Not at h3
    obtain ⟨F, hF, hiF, hjF⟩ := clique2 i j hij
    refine ⟨F, hF, fun l hl => ?_⟩
    by_cases hli : l = i
    · subst hli; exact hiF
    by_cases hlj : l = j
    · subst hlj; exact hjF
    exact absurd hl (h3 l hli hlj)
  obtain ⟨k, hki, hkj, hk⟩ := h3
  have hik := adj_of_exceptional c hc (Ne.symm hki) hi hk
  have hjk := adj_of_exceptional c hc (Ne.symm hkj) hj hk
  obtain ⟨F, hF, hiF, hjF, hkF⟩ := clique3 i j k hij hik hjk
  refine ⟨F, hF, fun l hl => ?_⟩
  by_cases hli : l = i
  · subst hli; exact hiF
  by_cases hlj : l = j
  · subst hlj; exact hjF
  by_cases hlk : l = k
  · subst hlk; exact hkF
  exact (no_K4 i j k l hij hik hjk (adj_of_exceptional c hc (Ne.symm hli) hi hl)
    (adj_of_exceptional c hc (Ne.symm hlj) hj hl) (adj_of_exceptional c hc (Ne.symm hlk) hk hl)).elim

/-! ## Independence of the vertices of a face -/

def negZ (x : Zφ) : Zφ := (-x.1, -x.2)

lemma ev_negZ (x : Zφ) : ev φ (negZ x) = -ev φ x := by simp only [ev, negZ]; push_cast; ring

/-- `det (p_a, p_b, p_d)` over `ℤ[φ]`, by the rule of Sarrus. -/
def detZ (a b d : Fin 12) : Zφ :=
  let m := fun x y z => mulZ (mulZ x y) z
  addZ (addZ (addZ (addZ (addZ
    (m (PZ a 0) (PZ b 1) (PZ d 2)) (negZ (m (PZ a 0) (PZ b 2) (PZ d 1))))
    (negZ (m (PZ a 1) (PZ b 0) (PZ d 2)))) (m (PZ a 1) (PZ b 2) (PZ d 0)))
    (m (PZ a 2) (PZ b 0) (PZ d 1))) (negZ (m (PZ a 2) (PZ b 1) (PZ d 0)))

lemma faces_detZ : ∀ F ∈ faces, detZ F.1 F.2.1 F.2.2 ≠ (0, 0) := by
  rw [faces_eq]; decide +kernel

lemma det_eq (a b d : Fin 12) : (Matrix.of ![p a, p b, p d]).det = ev φ (detZ a b d) := by
  rw [Matrix.det_fin_three]
  simp only [detZ, ev_addZ, ev_negZ, ev_mulZ Real.goldenRatio_sq]
  simp [p, P]
  ring

/-- The position vectors of every face are linearly independent (nonzero determinant). -/
theorem face_det_ne_zero : ∀ F ∈ faces, (Matrix.of ![p F.1, p F.2.1, p F.2.2]).det ≠ 0 := by
  intro F hF h0
  rw [det_eq] at h0
  obtain ⟨h1, h2⟩ := ev_eq_zero (a := (detZ F.1 F.2.1 F.2.2).1) (b := (detZ F.1 F.2.1 F.2.2).2)
    (by simpa [ev] using h0)
  exact faces_detZ F hF (Prod.ext h1 h2)

/-- **The form used in the supplement**: weights supported on the exceptional set with
`∑ s_i p_i = 0` vanish. -/
theorem exceptional_support (c : Fin 3 → ℝ) (hc : c ∈ interior (convexHull ℝ (Set.range p)))
    (s : Fin 12 → ℝ) (hs : ∀ i, s i ≠ 0 → p i ⬝ᵥ c = φ) (hsum : ∑ i, s i • p i = 0) : s = 0 := by
  classical
  obtain ⟨F, hF, hZ⟩ := exceptional_set c hc
  obtain ⟨hab, had, hbd⟩ := faces_distinct F hF
  have hoff : ∀ i, inF F i = false → s i = 0 := fun i hi => by
    by_contra h
    have := hZ i (hs i h)
    simp [hi] at this
  have hsum3 : s F.1 • p F.1 + s F.2.1 • p F.2.1 + s F.2.2 • p F.2.2 = 0 := by
    rw [← hsum, ← Finset.sum_subset (Finset.subset_univ {F.1, F.2.1, F.2.2})]
    · rw [Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd, add_assoc]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [hoff x (by simp [inF, hx.1, hx.2.1, hx.2.2]), zero_smul]
  have hv : ![s F.1, s F.2.1, s F.2.2] ᵥ* Matrix.of ![p F.1, p F.2.1, p F.2.2] = 0 := by
    rw [vecMul_eq_sum, Fin.sum_univ_three]
    exact hsum3
  have h0 := eq_zero_of_vecMul_eq_zero (face_det_ne_zero F hF) hv
  have e1 := congrFun h0 0
  have e2 := congrFun h0 1
  have e3 := congrFun h0 2
  simp at e1 e2 e3
  funext i
  by_cases hiF : inF F i = true
  · simp only [inF, Bool.or_eq_true, beq_iff_eq] at hiF
    rcases hiF with (rfl | rfl) | rfl <;> simp [e1, e2, e3]
  · simpa using hoff i (by simpa using hiF)

/-- info: 'IcoExceptional.exceptional_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exceptional_support

end IcoExceptional
