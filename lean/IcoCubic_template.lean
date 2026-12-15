import Mathlib
import IcoCommon
import IcoExceptional
import IcoFixed27

/-!
# The Cramer step: the 30 cubic edge equations are independent

All-centres supplement (`../supplement/Icosahedral-star.md`), §3.

**The system.** Write each homogeneous cubic piece as a symmetric trilinear form `T_f`.
The unknowns are `g_i = T(v_i, v_i, -)` (36 numbers) and `t_f = T_f(v_i, v_j, v_k)` (20 numbers),
with `v_i = p_i - c`. For an edge `ij` with faces `f = ijk` and `f' = ijl`, the `C¹` condition
leaves the single scalar equation `T_f(v_i, v_j, v_l) = t_{f'}`. The functional
`ℓ = T_f(v_i, v_j, -)` satisfies `ℓ v_i = g_i · v_j`, `ℓ v_j = g_j · v_i`, `ℓ v_k = t_f`.
Expanding `v_l = α v_i + β v_j + γ v_k` (**Cramer**) gives the edge functional `E c e g t` below.
`E_trilinear` proves that this is exactly `ℓ v_l − t_{f'}` for any such linear `ℓ`.

**The Cramer step** (`alpha_eq`, `beta_eq`): `α = μ_e H_i / D_e` and `β = μ_e H_j / D_e`, where
* `H_i = φ − p_i · c`;
* `D_e = det(v_i, v_j, v_k) ≠ 0`;
* `μ_e = ±2` is one constant **shared by both endpoints**. This is the supplement's
  "the two coefficients have the same sign". `C_i = det(v_l, v_j, v_k)` is three consecutive
  vertices of `i`'s pentagon seen from `c`, so it is proportional to `H_i`.

**Main theorem** (`cubic_independent`): for every `c` in the interior of the icosahedron, a row
dependency `λ` of the 30 edge functionals is zero. So the cubic system has rank 30, and
`dim 𝒮₃ = 56 − 30 = 26`, `rank D₃ = 74`.

**Proof (supplement §3).**
1. The `g_i`-coefficients of `∑ λ_e E_e` give `H_i ∑_{e ∋ i} u_e v_other = 0` with
   `u_e = λ_e μ_e / D_e`.
2. Off the exceptional set this forces `∑_{e ∋ i} u_e p_other = 0`.
3. By `exceptional_set` all exceptional vertices lie in one face `F`, so these equations hold at
   the 9 vertices outside `F`. That system is `M_F u = 0`, and `fixed27_injective` (the fixed
   27 × 27 determinant) gives `u = 0` off `F`.
4. The `t_f`-coefficients then kill the three edges of `F`.

Finite facts (the edge table, `μ_e`, face-plane values) are decided by evaluation over `ℤ[φ]`.
-/

open Matrix Ico IcoExceptional
open scoped goldenRatio

namespace IcoCubic

def adj (i j : Fin 12) : Prop := dotZ i j = (0, 1)

instance : DecidableRel adj := fun i j => inferInstanceAs (Decidable (dotZ i j = (0, 1)))

/-! ## The edge table -/

/-- Edge `e`: `(i, j, k, l)` with `i < j` the endpoints (in the order of `edges`) and `k, l` the
two common neighbours (third vertices of the faces `f = ijk`, `f' = ijl`). -/
def ET : Fin 30 → Fin 12 × Fin 12 × Fin 12 × Fin 12 :=
  @@ET@@

/-- `μ_e`: `det(p_l, p_j, p_k) = μ_e φ`. -/
def MU : Fin 30 → ℤ := @@MU@@

/-- Index in `faces` of `f = ijk`. -/
def FK : Fin 30 → Fin 20 := @@FK@@

/-- Index in `faces` of `f' = ijl`. -/
def FL : Fin 30 → Fin 20 := @@FL@@

abbrev ei (e : Fin 30) : Fin 12 := (ET e).1
abbrev ej (e : Fin 30) : Fin 12 := (ET e).2.1
abbrev ek (e : Fin 30) : Fin 12 := (ET e).2.2.1
abbrev el (e : Fin 30) : Fin 12 := (ET e).2.2.2

def faceAt (f : Fin 20) : Fin 12 × Fin 12 × Fin 12 := faces.getD f.val (0, 0, 0)

/-- The table is the icosahedron's: `edges` in order, `k, l` the common neighbours, and
`FK, FL` the faces `ijk`, `ijl`. -/
theorem table_spec : ∀ e : Fin 30,
    (ei e, ej e) = edges.getD e.val (0, 0) ∧ adj (ei e) (ek e) ∧ adj (ej e) (ek e) ∧
    adj (ei e) (el e) ∧ adj (ej e) (el e) ∧ ek e ≠ el e ∧ ei e ≠ ej e ∧
    inF (faceAt (FK e)) (ei e) ∧ inF (faceAt (FK e)) (ej e) ∧ inF (faceAt (FK e)) (ek e) ∧
    inF (faceAt (FL e)) (ei e) ∧ inF (faceAt (FL e)) (ej e) ∧ inF (faceAt (FL e)) (el e) ∧
    FK e ≠ FL e := by
  decide +kernel

lemma adj_ij : ∀ e : Fin 30, adj (ei e) (ej e) := by decide +kernel

/-! ## Real geometry -/

noncomputable def v (c : Fin 3 → ℝ) (i : Fin 12) : Fin 3 → ℝ := p i - c

noncomputable def H (c : Fin 3 → ℝ) (i : Fin 12) : ℝ := φ - p i ⬝ᵥ c

noncomputable def det3 (a b d : Fin 3 → ℝ) : ℝ := (Matrix.of ![a, b, d]).det

def cr (u w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]

/-- Cramer's rule in dimension 3. -/
lemma cramer3 (a b d x : Fin 3 → ℝ) :
    det3 a b d • x = det3 x b d • a + det3 a x d • b + det3 a b x • d := by
  ext r; fin_cases r <;> simp [det3, det_fin_three] <;> ring

/-- Translating the three vectors by `c`. -/
lemma det_shift (a b d c : Fin 3 → ℝ) :
    det3 (a - c) (b - c) (d - c) = det3 a b d - c ⬝ᵥ (cr a b + cr b d + cr d a) := by
  simp [det3, det_fin_three, cr, dotProduct, Fin.sum_univ_three]; ring

/-- `D_e = det(v_i, v_j, v_k)`, and the Cramer coefficients of `v_l`. -/
noncomputable def D (c : Fin 3 → ℝ) (e : Fin 30) : ℝ := det3 (v c (ei e)) (v c (ej e)) (v c (ek e))
noncomputable def cA (c : Fin 3 → ℝ) (e : Fin 30) : ℝ :=
  det3 (v c (el e)) (v c (ej e)) (v c (ek e)) / D c e
noncomputable def cB (c : Fin 3 → ℝ) (e : Fin 30) : ℝ :=
  det3 (v c (ei e)) (v c (el e)) (v c (ek e)) / D c e
noncomputable def cG (c : Fin 3 → ℝ) (e : Fin 30) : ℝ :=
  det3 (v c (ei e)) (v c (ej e)) (v c (el e)) / D c e

lemma coords (c : Fin 3 → ℝ) (e : Fin 30) (hD : D c e ≠ 0) :
    cA c e • v c (ei e) + cB c e • v c (ej e) + cG c e • v c (ek e) = v c (el e) := by
  have h := cramer3 (v c (ei e)) (v c (ej e)) (v c (ek e)) (v c (el e))
  rw [← D] at h
  have h' := congrArg (fun y => (D c e)⁻¹ • y) h
  simp only [smul_add, smul_smul, inv_mul_cancel₀ hD, one_smul] at h'
  rw [h']
  simp only [cA, cB, cG, div_eq_inv_mul]

/-- **The edge functional** on the unknowns `g : Fin 12 → ℝ³`, `t : Fin 20 → ℝ`. -/
noncomputable def E (c : Fin 3 → ℝ) (e : Fin 30) (g : Fin 12 → Fin 3 → ℝ) (t : Fin 20 → ℝ) : ℝ :=
  cA c e * (g (ei e) ⬝ᵥ v c (ej e)) + cB c e * (g (ej e) ⬝ᵥ v c (ei e)) + cG c e * t (FK e) -
    t (FL e)

/-- `E` is `T_f(v_i, v_j, v_l) − t_{f'}` for the functional `ℓ = T_f(v_i, v_j, -)`. -/
theorem E_trilinear (c : Fin 3 → ℝ) (e : Fin 30) (hD : D c e ≠ 0) (g : Fin 12 → Fin 3 → ℝ)
    (t : Fin 20 → ℝ) (ℓ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (hi : ℓ (v c (ei e)) = g (ei e) ⬝ᵥ v c (ej e))
    (hj : ℓ (v c (ej e)) = g (ej e) ⬝ᵥ v c (ei e)) (hk : ℓ (v c (ek e)) = t (FK e)) :
    ℓ (v c (el e)) - t (FL e) = E c e g t := by
  rw [← coords c e hD, map_add, map_add, map_smul, map_smul, map_smul, hi, hj, hk]
  simp [E, smul_eq_mul]

/-! ## `ℤ[φ]` bookkeeping -/

def subZ (x y : Zφ) : Zφ := addZ x (negZ y)

def crZ (u w : Fin 3 → Zφ) : Fin 3 → Zφ :=
  ![subZ (mulZ (u 1) (w 2)) (mulZ (u 2) (w 1)), subZ (mulZ (u 2) (w 0)) (mulZ (u 0) (w 2)),
    subZ (mulZ (u 0) (w 1)) (mulZ (u 1) (w 0))]

def csZ (a b d : Fin 12) : Fin 3 → Zφ := fun r =>
  addZ (addZ (crZ (PZ a) (PZ b) r) (crZ (PZ b) (PZ d) r)) (crZ (PZ d) (PZ a) r)

def vdotZ (u w : Fin 3 → Zφ) : Zφ :=
  addZ (addZ (mulZ (u 0) (w 0)) (mulZ (u 1) (w 1))) (mulZ (u 2) (w 2))

lemma ev_subZ (x y : Zφ) : ev φ (subZ x y) = ev φ x - ev φ y := by
  rw [subZ, ev_addZ, ev_negZ]; ring

lemma cs_eq (a b d : Fin 12) :
    cr (p a) (p b) + cr (p b) (p d) + cr (p d) (p a) = fun r => ev φ (csZ a b d r) := by
  funext r
  fin_cases r <;>
    simp [cr, csZ, crZ, ev_addZ, ev_subZ, ev_mulZ Real.goldenRatio_sq, p, P]

lemma dot_ev (m : Fin 12) (u : Fin 3 → Zφ) :
    p m ⬝ᵥ (fun r => ev φ (u r)) = ev φ (vdotZ (PZ m) u) := by
  simp [dotProduct, Fin.sum_univ_three, vdotZ, ev_addZ, ev_mulZ Real.goldenRatio_sq, p, P]

lemma det3_p (a b d : Fin 12) : det3 (p a) (p b) (p d) = ev φ (detZ a b d) := det_eq a b d

lemma det3_v (c : Fin 3 → ℝ) (a b d : Fin 12) :
    det3 (v c a) (v c b) (v c d) = ev φ (detZ a b d) - c ⬝ᵥ (fun r => ev φ (csZ a b d r)) := by
  rw [v, v, v, det_shift, det3_p, cs_eq]

/-! ## The Cramer step: `α = μ H_i / D`, `β = μ H_j / D` -/

lemma mu_spec : ∀ e : Fin 30, MU e ≠ 0 ∧
    detZ (el e) (ej e) (ek e) = (0, MU e) ∧
    (∀ r, csZ (el e) (ej e) (ek e) r = (MU e * (PZ (ei e) r).1, MU e * (PZ (ei e) r).2)) ∧
    detZ (ei e) (el e) (ek e) = (0, MU e) ∧
    (∀ r, csZ (ei e) (el e) (ek e) r = (MU e * (PZ (ej e) r).1, MU e * (PZ (ej e) r).2)) := by
  decide +kernel

lemma vec_scale (μ : ℤ) (m : Fin 12) (c : Fin 3 → ℝ) :
    c ⬝ᵥ (fun r => ev φ ((μ * (PZ m r).1, μ * (PZ m r).2) : Zφ)) = μ * (p m ⬝ᵥ c) := by
  simp only [dotProduct, Fin.sum_univ_three, ev, p, P]; push_cast; ring

/-- `C_i = det(v_l, v_j, v_k) = μ_e H_i`. -/
lemma Ci_eq (c : Fin 3 → ℝ) (e : Fin 30) :
    det3 (v c (el e)) (v c (ej e)) (v c (ek e)) = MU e * H c (ei e) := by
  obtain ⟨-, h1, h2, -, -⟩ := mu_spec e
  rw [det3_v, h1, funext h2, vec_scale]
  simp [ev, H]; ring

/-- `C_j = det(v_i, v_l, v_k) = μ_e H_j`, the **same** `μ_e`. -/
lemma Cj_eq (c : Fin 3 → ℝ) (e : Fin 30) :
    det3 (v c (ei e)) (v c (el e)) (v c (ek e)) = MU e * H c (ej e) := by
  obtain ⟨-, -, -, h1, h2⟩ := mu_spec e
  rw [det3_v, h1, funext h2, vec_scale]
  simp [ev, H]; ring

lemma alpha_eq (c : Fin 3 → ℝ) (e : Fin 30) : cA c e = MU e * H c (ei e) / D c e := by
  rw [cA, Ci_eq]

lemma beta_eq (c : Fin 3 → ℝ) (e : Fin 30) : cB c e = MU e * H c (ej e) / D c e := by
  rw [cB, Cj_eq]

/-! ## Face determinants are nonzero at interior centres -/

lemma tri_spec : ∀ a b d : Fin 12, adj a b → adj a d → adj b d →
    (csZ a b d ≠ fun _ => (0, 0)) ∧
    ((∀ m, subZ (detZ a b d) (vdotZ (PZ m) (csZ a b d)) ∈ [(0, 0), (4, 0), (0, 4), (4, 4)]) ∨
     (∀ m, subZ (detZ a b d) (vdotZ (PZ m) (csZ a b d)) ∈ [(0, 0), (-4, 0), (0, -4), (-4, -4)])) := by
  decide +kernel

lemma tri_ne (c : Fin 3 → ℝ) (hc : c ∈ interior (convexHull ℝ (Set.range p))) {a b d : Fin 12}
    (hab : adj a b) (had : adj a d) (hbd : adj b d) : det3 (v c a) (v c b) (v c d) ≠ 0 := by
  obtain ⟨hw, hs⟩ := tri_spec a b d hab had hbd
  set w : Fin 3 → ℝ := fun r => ev φ (csZ a b d r) with hw_def
  set M : ℝ := ev φ (detZ a b d)
  have hw0 : w ≠ 0 := by
    intro h0
    apply hw
    funext r
    have hr := congrFun h0 r
    simp only [hw_def, Pi.zero_apply, ev] at hr
    obtain ⟨e1, e2⟩ := ev_eq_zero hr
    exact Prod.ext e1 e2
  have hval : ∀ m, M - w ⬝ᵥ p m = ev φ (subZ (detZ a b d) (vdotZ (PZ m) (csZ a b d))) := by
    intro m; rw [ev_subZ, dotProduct_comm, dot_ev]
  have h1 := Real.one_lt_goldenRatio
  rw [det3_v, dotProduct_comm]
  rcases hs with hs | hs
  · have hM : ∀ m, w ⬝ᵥ p m ≤ M := by
      intro m
      have := hval m
      rcases List.mem_cons.mp (hs m) with e | e
      · rw [e] at this; simp [ev] at this; linarith
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e | e <;> rw [e] at this <;> simp [ev] at this <;> linarith
    have := lt_of_mem_interior c hc w hw0 M hM
    linarith
  · have hM : ∀ m, (-w) ⬝ᵥ p m ≤ -M := by
      intro m
      have := hval m
      rw [neg_dotProduct]
      rcases List.mem_cons.mp (hs m) with e | e
      · rw [e] at this; simp [ev] at this; linarith
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e | e <;> rw [e] at this <;> simp [ev] at this <;> linarith
    have := lt_of_mem_interior c hc (-w) (neg_ne_zero.mpr hw0) (-M) hM
    rw [neg_dotProduct] at this
    linarith

lemma D_ne (c : Fin 3 → ℝ) (hc : c ∈ interior (convexHull ℝ (Set.range p))) (e : Fin 30) :
    D c e ≠ 0 := by
  obtain ⟨-, h1, h2, -⟩ := table_spec e
  exact tri_ne c hc (adj_ij e) h1 h2

lemma cG_ne (c : Fin 3 → ℝ) (hc : c ∈ interior (convexHull ℝ (Set.range p))) (e : Fin 30) :
    cG c e ≠ 0 := by
  obtain ⟨-, -, -, h3, h4, -⟩ := table_spec e
  exact div_ne_zero (tri_ne c hc (adj_ij e) h3 h4) (D_ne c hc e)

/-! ## Step 1–2: the vertex equations -/

/-- The neighbour of `i` along edge `e` (or `0` if `i ∉ e`), as a real vector. -/
noncomputable def oth (x : Fin 12 → Fin 3 → ℝ) (e : Fin 30) (i : Fin 12) : Fin 3 → ℝ :=
  if ei e = i then x (ej e) else if ej e = i then x (ei e) else 0

/-- 1 if `i ∈ e`. -/
def inc (e : Fin 30) (i : Fin 12) : ℝ := if ei e = i ∨ ej e = i then 1 else 0

lemma oth_v (c : Fin 3 → ℝ) (e : Fin 30) (i : Fin 12) : oth (v c) e i = oth p e i - inc e i • c := by
  unfold oth inc v
  split_ifs with h1 h2 h3 h4 <;> simp_all

lemma dot_oth (e : Fin 30) (i : Fin 12) : p i ⬝ᵥ oth p e i = inc e i * φ := by
  unfold oth inc
  have ha := adj_ij e
  have hne := (table_spec e).2.2.2.2.2.2.1
  by_cases h1 : ei e = i
  · subst h1
    simp only [↓reduceIte, true_or, one_mul]
    rw [dot_eq]; unfold adj at ha; rw [ha]; simp [ev]
  · by_cases h2 : ej e = i
    · subst h2
      simp only [h1, ↓reduceIte, or_true, one_mul]
      rw [dot_eq, dot_symm]; unfold adj at ha; rw [ha]; simp [ev]
    · simp [h1, h2]

section Dependency

variable (c : Fin 3 → ℝ) (lam : Fin 30 → ℝ) (hlam : ∀ g t, ∑ e, lam e * E c e g t = 0)
include hlam

/-- The weights of the supplement: `u_e = λ_e μ_e / D_e`. -/
noncomputable def u (e : Fin 30) : ℝ := lam e * MU e / D c e

/-- Step 1: the `g_i`-coefficients. -/
lemma vertex_v (i : Fin 12) : H c i • ∑ e, u c lam e • oth (v c) e i = 0 := by
  set V : Fin 3 → ℝ := ∑ e, lam e • (if ei e = i then cA c e • v c (ej e)
    else if ej e = i then cB c e • v c (ei e) else 0) with hV
  have hx : ∀ x : Fin 3 → ℝ, x ⬝ᵥ V = 0 := by
    intro x
    have h := hlam (fun m => if m = i then x else 0) 0
    rw [← h, hV, dotProduct_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hne := (table_spec e).2.2.2.2.2.2.1
    rw [dotProduct_smul, smul_eq_mul]
    congr 1
    by_cases h1 : ei e = i
    · have h2 : ej e ≠ i := fun h2 => hne (h1.trans h2.symm)
      simp [E, h1, h2, dotProduct_smul]
    · by_cases h2 : ej e = i
      · simp [E, h1, h2, dotProduct_smul]
      · simp [E, h1, h2]
  have hV0 : V = 0 := dotProduct_self_eq_zero.mp (hx V)
  rw [← hV0, hV, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hne := (table_spec e).2.2.2.2.2.2.1
  unfold oth u
  rw [alpha_eq, beta_eq]
  by_cases h1 : ei e = i
  · have h2 : ej e ≠ i := fun h2 => hne (h1.trans h2.symm)
    simp only [h1, ↓reduceIte, smul_smul]
    congr 1; ring
  · by_cases h2 : ej e = i
    · simp only [h1, h2, ↓reduceIte, smul_smul]
      congr 1; ring
    · simp [h1, h2]

/-- Step 2: off the exceptional set, `∑_{e ∋ i} u_e p_other = 0`. -/
lemma vertex_p (i : Fin 12) (hi : p i ⬝ᵥ c ≠ φ) : ∑ e, u c lam e • oth p e i = 0 := by
  have hH : H c i ≠ 0 := fun h => hi (by unfold H at h; linarith)
  have h1 := vertex_v c lam hlam i
  rw [smul_eq_zero] at h1
  have hv : ∑ e, u c lam e • oth (v c) e i = 0 := h1.resolve_left hH
  set σ := ∑ e, u c lam e * inc e i with hσ
  have hp : ∑ e, u c lam e • oth p e i = σ • c := by
    simp only [oth_v, smul_sub, Finset.sum_sub_distrib, smul_smul] at hv
    rw [sub_eq_zero.mp hv, hσ, Finset.sum_smul]
  have hdot := congrArg (p i ⬝ᵥ ·) hp
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dot_oth] at hdot
  have hσφ : σ * φ = σ * (p i ⬝ᵥ c) := by
    rw [hσ, Finset.sum_mul]; rw [← hdot]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hσ0 : σ = 0 := by
    by_contra h
    exact hi (mul_left_cancel₀ h hσφ).symm
  rw [hp, hσ0, zero_smul]

end Dependency

/-! ## Step 3: the bridge to `M_F` -/

/-- The edge index of a pair. -/
def eidx (x : Fin 12 × Fin 12) : Fin 30 :=
  ((List.finRange 30).find? fun e => (ei e, ej e) == x).getD 0

def inside (e : Fin 30) (F : Fin 12 × Fin 12 × Fin 12) : Bool := inF F (ei e) && inF F (ej e)

/-- Column `c` of `M_F` as an edge index. -/
def sig (F : Fin 12 × Fin 12 × Fin 12) (k : Fin 27) : Fin 30 := eidx ((colsF F).getD k.val (0, 0))

lemma bridge_spec : ∀ F ∈ faces,
    (∀ k : Fin 27, (ei (sig F k), ej (sig F k)) = (colsF F).getD k.val (0, 0) ∧
      inside (sig F k) F = false) ∧
    (∀ k k' : Fin 27, sig F k = sig F k' → k = k') ∧
    (∀ e : Fin 30, inside e F = false → ∃ k, sig F k = e) ∧
    (∀ r : Fin 27, inF F ((rowsF F).getD (r.val / 3) 0) = false) := by
  rw [faces_eq]; decide +kernel

lemma face_step : ∀ F ∈ faces, ∀ e0 : Fin 30, inside e0 F = true →
    ∃ f : Fin 20, (FK e0 = f ∨ FL e0 = f) ∧
      ∀ e : Fin 30, e ≠ e0 → (FK e = f ∨ FL e = f) → inside e F = false := by
  rw [faces_eq]; decide +kernel

/-- **The Cramer step, concluded**: at every interior centre the 30 cubic edge equations are
linearly independent (no nonzero row dependency). -/
theorem cubic_independent (c : Fin 3 → ℝ) (hc : c ∈ interior (convexHull ℝ (Set.range p)))
    (lam : Fin 30 → ℝ) (hlam : ∀ g t, ∑ e, lam e * E c e g t = 0) : lam = 0 := by
  classical
  obtain ⟨F, hF, hZ⟩ := exceptional_set c hc
  obtain ⟨hcol, hinj, hsurj, hrow⟩ := bridge_spec F hF
  -- vertex equations at the nine vertices outside `F`
  have hvert : ∀ i, inF F i = false → ∑ e, u c lam e • oth p e i = 0 := by
    intro i hi
    refine vertex_p c lam hlam i fun h => ?_
    have := hZ i h
    rw [hi] at this
    exact Bool.false_ne_true this
  -- they are `M_F u' = 0`
  set u' : Fin 27 → ℝ := fun k => u c lam (sig F k) with hu'
  have hMF : IcoFixed27.MF F φ *ᵥ u' = 0 := by
    funext r
    set i := (rowsF F).getD (r.val / 3) 0 with hi_def
    set a : Fin 3 := ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩ with ha_def
    have hiF := hrow r
    have hrow_eq : ∀ k : Fin 27, IcoFixed27.MF F φ r k * u' k = u c lam (sig F k) * oth p (sig F k) i a := by
      intro k
      obtain ⟨hk, -⟩ := hcol k
      simp only [IcoFixed27.MF, Matrix.of_apply, hu', oth]
      rw [← hk]
      simp only [← hi_def, ← ha_def]
      split_ifs <;> simp [mul_comm, p]
    have hsum : ∑ k : Fin 27, u c lam (sig F k) * oth p (sig F k) i a =
        ∑ e : Fin 30, u c lam e * oth p e i a := by
      rw [← Finset.sum_image (f := fun e => u c lam e * oth p e i a)
        (fun k _ k' _ h => hinj k k' h)]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      have hin : inside e F = true := by
        by_contra h
        obtain ⟨k, hk⟩ := hsurj e (by simpa using h)
        exact he (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
      simp only [inside, Bool.and_eq_true] at hin
      have h1 : ei e ≠ i := fun h => by rw [h, hiF] at hin; exact Bool.false_ne_true hin.1
      have h2 : ej e ≠ i := fun h => by rw [h, hiF] at hin; exact Bool.false_ne_true hin.2
      simp [oth, h1, h2]
    simp only [mulVec, dotProduct, Pi.zero_apply]
    rw [Finset.sum_congr rfl fun k _ => hrow_eq k, hsum]
    have := congrFun (hvert i hiF) a
    simpa [Finset.sum_apply, smul_eq_mul] using this
  have hu0 := IcoFixed27.fixed27_injective F hF u' hMF
  -- so `λ_e = 0` off `F`
  have hout : ∀ e, inside e F = false → lam e = 0 := by
    intro e he
    obtain ⟨k, rfl⟩ := hsurj e he
    have h := congrFun hu0 k
    simp only [hu', u, Pi.zero_apply] at h
    have hmu : (MU (sig F k) : ℝ) ≠ 0 := by exact_mod_cast (mu_spec _).1
    rcases div_eq_zero_iff.mp h with h | h
    · exact (mul_eq_zero.mp h).resolve_right hmu
    · exact absurd h (D_ne c hc _)
  -- Step 4: the face equations kill the three edges of `F`
  funext e0
  by_cases hin : inside e0 F = true
  · obtain ⟨f, hf, hoth⟩ := face_step F hF e0 hin
    have h := hlam 0 (fun f' => if f' = f then 1 else 0)
    have hterm : ∀ e, lam e * E c e 0 (fun f' => if f' = f then 1 else 0) =
        if e = e0 then lam e0 * ((if FK e0 = f then cG c e0 else 0) - if FL e0 = f then 1 else 0)
        else 0 := by
      intro e
      by_cases he : e = e0
      · subst he; simp [E]
      · simp only [he, ↓reduceIte]
        by_cases hfe : FK e = f ∨ FL e = f
        · rw [hout e (hoth e he hfe), zero_mul]
        · push Not at hfe
          simp [E, hfe.1, hfe.2]
    rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_ite_eq'] at h
    simp only [Finset.mem_univ, ↓reduceIte] at h
    have hKL := (table_spec e0).2.2.2.2.2.2.2.2.2.2.2.2.2
    rcases hf with hf | hf
    · have hl : FL e0 ≠ f := fun h' => hKL (hf.trans h'.symm)
      simp only [hf, ↓reduceIte, hl, sub_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (cG_ne c hc e0)
    · have hk : FK e0 ≠ f := fun h' => hKL (h'.trans hf.symm)
      simp only [hf, ↓reduceIte, hk, zero_sub] at h
      simpa using h
  · exact hout e0 (by simpa using hin)

/-- info: 'IcoCubic.cubic_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubic_independent

end IcoCubic
