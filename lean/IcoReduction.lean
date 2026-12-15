import Mathlib
import IcoCommon
import IcoExceptional
import IcoConjugate
import IcoCubic

/-!
# From C¹ splines to the linear systems: dimensions in degrees 2 and 3

All-centres supplement (`../supplement/Icosahedral-star.md`), §2–§3, the "spline-to-system"
reductions.

**Splines.** Put the origin at the centre: `X = x − c`. On the star `Δ_c` a homogeneous spline of
degree `m` is one homogeneous piece per tetrahedron (face `f` of the icosahedron):
* degree 2: `X ↦ X · B_f X` with `B_f` symmetric (`Q2`);
* degree 3: `X ↦ T_f(X, X, X)` with `T_f` a symmetric coefficient tensor (`K3`, `tri`).

The 30 interior faces are the cones over the edges `ij`; the one over edge `e` separates the
tetrahedra `FK e` and `FL e` (`IcoCubic.table_spec`). A spline is `C¹` when, across every interior
face, the difference of the two pieces **and its gradient** vanish on the plane of that face,
`span{v_i, v_j}`. This is the usual definition of `C¹` for polynomial pieces: a polynomial identity
on the shared triangle extends to its plane. `quad_deriv` and `cub_deriv` prove that the gradients
used here (`2 B X` and `grad3`) are the actual derivatives along every line.

**Results.** For every `c` in the interior of the icosahedron:
* `finrank_Spl2 : finrank ℝ (Spl2 c) = 9`. These are the 6 global quadratics plus 3 extra modes.
* `finrank_Spl3 : finrank ℝ (Spl3 c) = 26`. These are the 10 global cubics plus 16.

Adding the constants (1) and the global linear functions (3) gives `dim S¹₂ = 13` and
`dim S¹₃ = 39` for the full spline spaces. That last step, the splitting of a `C¹` piecewise
polynomial into homogeneous parts about `c`, is standard and is **not** formalised here.

**Proof.**
* `Spl2 c ≃ₗ Sys1 c`. A spline maps to its vertex gradients `g_i = B_f v_i`; these are well defined
  because the faces around a vertex are linked through interior faces containing it. The inverse
  builds `B_f` from its values on the basis `v_a, v_b, v_d`.
  - `Sys1 c = ker Agrad` is the solution space of (1), `g_i · v_j = g_j · v_i`. Its dimension is
    `36 − rank`.
  - The row dependencies of `Agrad` are `IcoConjugate.SolC c`, of dimension 3
    (`finrank_solC`). So the rank is 27 and `dim = 9`.
* `Spl3 c ≃ₗ Sys3 c`, with `g_i = T_f(v_i, v_i, -)` and `t_f = T_f(v_a, v_b, v_d)`.
  - `Sys3 c` is the kernel of the 30 edge functionals `IcoCubic.E`. They are independent
    (`cubic_independent`), so `dim = 56 − 30 = 26`.
  - The inverse builds `T_f` from its ten values on the basis (`IcoCubic.E_trilinear` and
    Cramer).
-/

open Matrix Module Ico IcoExceptional IcoCubic
open scoped goldenRatio

namespace IcoReduction

/-! ## Faces -/

abbrev fa (f : Fin 20) : Fin 12 := (faceAt f).1
abbrev fb (f : Fin 20) : Fin 12 := (faceAt f).2.1
abbrev fd (f : Fin 20) : Fin 12 := (faceAt f).2.2

/-- The vertices of face `f` as a map `Fin 3 → Fin 12`. -/
def fw (f : Fin 20) : Fin 3 → Fin 12 := ![fa f, fb f, fd f]

lemma faces_tri : ∀ f : Fin 20, adj (fa f) (fb f) ∧ adj (fa f) (fd f) ∧ adj (fb f) (fd f) := by
  decide +kernel

lemma faces_ne : ∀ f : Fin 20, fa f ≠ fb f ∧ fa f ≠ fd f ∧ fb f ≠ fd f := by decide +kernel

lemma inF_iff (f : Fin 20) (x : Fin 12) : inF (faceAt f) x = true ↔ ∃ r, fw f r = x := by
  constructor
  · intro h
    simp only [inF, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
  · rintro ⟨r, rfl⟩
    fin_cases r <;> simp [inF, fw]

/-- Interior faces containing `x` link `f` and `f'`. -/
def R (x : Fin 12) (f f' : Fin 20) : Prop :=
  ∃ e : Fin 30, (ei e = x ∨ ej e = x) ∧ ((FK e = f ∧ FL e = f') ∨ (FK e = f' ∧ FL e = f))

instance (x : Fin 12) (f f' : Fin 20) : Decidable (R x f f') := by unfold R; infer_instance

/-- Around every vertex the faces are linked by at most two interior faces containing it. -/
lemma link : ∀ x : Fin 12, ∀ f f' : Fin 20, inF (faceAt f) x = true → inF (faceAt f') x = true →
    f = f' ∨ R x f f' ∨ ∃ f1, R x f f1 ∧ R x f1 f' := by
  decide +kernel

/-- A face containing `x`. -/
def F0 (x : Fin 12) : Fin 20 := ((List.finRange 20).find? fun f => inF (faceAt f) x).getD 0

lemma F0_spec : ∀ x : Fin 12, inF (faceAt (F0 x)) x = true := by decide +kernel

lemma pair_edge : ∀ r s : Fin 12, adj r s →
    ∃ e : Fin 30, (ei e = r ∧ ej e = s) ∨ (ei e = s ∧ ej e = r) := by decide +kernel

/-- The interior face of edge `e` contains `ei e` and `ej e`, and lies in both tetrahedra. -/
lemma edge_faces (e : Fin 30) :
    inF (faceAt (FK e)) (ei e) = true ∧ inF (faceAt (FK e)) (ej e) = true ∧
    inF (faceAt (FL e)) (ei e) = true ∧ inF (faceAt (FL e)) (ej e) = true := by
  have h := table_spec e
  exact ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-! ## Linear-algebra helpers -/

section Helpers

/-- The dot product with a fixed vector, as a linear functional. -/
def dotL (g : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun z := g ⬝ᵥ z
  map_add' := dotProduct_add g
  map_smul' r z := by simp [dotProduct_smul]

/-- A linear functional vanishing on a basis (nonzero `det3`) vanishes. -/
lemma vanish3 {a b d : Fin 3 → ℝ} (hdet : det3 a b d ≠ 0) (ℓ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (ha : ℓ a = 0) (hb : ℓ b = 0) (hd : ℓ d = 0) (z : Fin 3 → ℝ) : ℓ z = 0 := by
  have h := cramer3 a b d z
  have h' : ℓ (det3 a b d • z) = 0 := by
    rw [h, map_add, map_add, map_smul, map_smul, map_smul, ha, hb, hd]; simp
  rw [map_smul, smul_eq_mul] at h'
  exact (mul_eq_zero.mp h').resolve_left hdet

lemma eq3 {a b d : Fin 3 → ℝ} (hdet : det3 a b d ≠ 0) (ℓ ℓ' : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (ha : ℓ a = ℓ' a) (hb : ℓ b = ℓ' b) (hd : ℓ d = ℓ' d) (z : Fin 3 → ℝ) : ℓ z = ℓ' z := by
  have := vanish3 hdet (ℓ - ℓ') (by simp [ha]) (by simp [hb]) (by simp [hd]) z
  simpa [sub_eq_zero] using this

/-- A vector whose dot products with a basis vanish is zero. -/
lemma vec_zero {a b d : Fin 3 → ℝ} (hdet : det3 a b d ≠ 0) (y : Fin 3 → ℝ)
    (ha : y ⬝ᵥ a = 0) (hb : y ⬝ᵥ b = 0) (hd : y ⬝ᵥ d = 0) : y = 0 := by
  have h := vanish3 hdet (dotL y) ha hb hd y
  exact dotProduct_self_eq_zero.mp h

end Helpers

variable (c : Fin 3 → ℝ)

/-- The face basis is a basis at interior centres. -/
lemma face_det (hc : c ∈ interior (convexHull ℝ (Set.range p))) (f : Fin 20) :
    det3 (v c (fa f)) (v c (fb f)) (v c (fd f)) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := faces_tri f
  exact tri_ne c hc h1 h2 h3

/-! ## Degree 2 -/

/-- The quadratic piece `X ↦ X · B X`. -/
def Q2 (B : Matrix (Fin 3) (Fin 3) ℝ) (X : Fin 3 → ℝ) : ℝ := X ⬝ᵥ (B *ᵥ X)

lemma sym_dot {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = B) (x y : Fin 3 → ℝ) :
    x ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ (B *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hB, dotProduct_comm]

/-- The gradient of `Q2 B` at `X` is `2 B X`: derivative along every line. -/
theorem quad_deriv {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = B) (X h : Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ => Q2 B (X + s • h)) (h ⬝ᵥ ((2 : ℝ) • (B *ᵥ X))) 0 := by
  have e : (fun s : ℝ => Q2 B (X + s • h)) =
      fun s => Q2 B X + s * (2 * (h ⬝ᵥ (B *ᵥ X))) + s ^ 2 * Q2 B h := by
    funext s
    simp only [Q2, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [sym_dot hB X h]; ring
  rw [e, dotProduct_smul, smul_eq_mul]
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (2 * (h ⬝ᵥ (B *ᵥ X)))).const_add (Q2 B X)
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (Q2 B h)
  convert h1.add h2 using 1
  · funext s; simp
  · simp

/-- Homogeneous quadratic `C¹` splines on `Δ_c`. -/
def Spl2 : Submodule ℝ (Fin 20 → Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {B | (∀ f, (B f)ᵀ = B f) ∧ ∀ e : Fin 30, ∀ s t : ℝ,
    Q2 (B (FK e) - B (FL e)) (s • v c (ei e) + t • v c (ej e)) = 0 ∧
    (B (FK e) - B (FL e)) *ᵥ (s • v c (ei e) + t • v c (ej e)) = 0}
  add_mem' := by
    rintro B B' ⟨h1, h2⟩ ⟨g1, g2⟩
    refine ⟨fun f => by simp [transpose_add, h1 f, g1 f], fun e s t => ?_⟩
    have hd : (B + B') (FK e) - (B + B') (FL e) = (B (FK e) - B (FL e)) + (B' (FK e) - B' (FL e)) := by
      simp only [Pi.add_apply]; abel
    rw [hd]
    obtain ⟨a1, a2⟩ := h2 e s t
    obtain ⟨b1, b2⟩ := g2 e s t
    refine ⟨?_, ?_⟩
    · simp only [Q2, add_mulVec, dotProduct_add] at *; rw [a2, b2]; simp
    · rw [add_mulVec, a2, b2, add_zero]
  zero_mem' := ⟨fun f => by simp, fun e s t => by simp [Q2]⟩
  smul_mem' := by
    rintro r B ⟨h1, h2⟩
    refine ⟨fun f => by simp [transpose_smul, h1 f], fun e s t => ?_⟩
    have hd : (r • B) (FK e) - (r • B) (FL e) = r • (B (FK e) - B (FL e)) := by
      simp only [Pi.smul_apply, smul_sub]
    rw [hd]
    obtain ⟨a1, a2⟩ := h2 e s t
    refine ⟨?_, ?_⟩
    · simp only [Q2, smul_mulVec, a2, smul_zero, dotProduct_zero]
    · rw [smul_mulVec, a2, smul_zero]

/-- The gradient system (1): `g_i · v_j − g_j · v_i` on each edge. -/
noncomputable def Agrad : (Fin 12 → Fin 3 → ℝ) →ₗ[ℝ] (Fin 30 → ℝ) where
  toFun g := fun e => g (ei e) ⬝ᵥ v c (ej e) - g (ej e) ⬝ᵥ v c (ei e)
  map_add' g g' := by funext e; simp only [Pi.add_apply, add_dotProduct]; ring
  map_smul' r g := by funext e; simp only [Pi.smul_apply, smul_dotProduct, smul_eq_mul, RingHom.id_apply]; ring

/-- Solutions of (1). -/
noncomputable abbrev Sys1 : Submodule ℝ (Fin 12 → Fin 3 → ℝ) := LinearMap.ker (Agrad c)

lemma mem_Sys1 (g : Fin 12 → Fin 3 → ℝ) :
    g ∈ Sys1 c ↔ ∀ e, g (ei e) ⬝ᵥ v c (ej e) = g (ej e) ⬝ᵥ v c (ei e) := by
  simp only [LinearMap.mem_ker]
  constructor
  · intro h e; have := congrFun h e; simp only [Agrad, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.zero_apply] at this; linarith
  · intro h; funext e; simp only [Agrad, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    rw [h e]; ring

section Deg2

variable {c}

lemma spl2_vx {B : Fin 20 → Matrix (Fin 3) (Fin 3) ℝ} (hB : B ∈ Spl2 c) (e : Fin 30) :
    B (FK e) *ᵥ v c (ei e) = B (FL e) *ᵥ v c (ei e) ∧
    B (FK e) *ᵥ v c (ej e) = B (FL e) *ᵥ v c (ej e) := by
  have h1 := (hB.2 e 1 0).2
  have h2 := (hB.2 e 0 1).2
  simp only [one_smul, zero_smul, add_zero, zero_add, sub_mulVec] at h1 h2
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

lemma spl2_R {B : Fin 20 → Matrix (Fin 3) (Fin 3) ℝ} (hB : B ∈ Spl2 c) {x : Fin 12} {f f' : Fin 20}
    (h : R x f f') : B f *ᵥ v c x = B f' *ᵥ v c x := by
  obtain ⟨e, hx, hf⟩ := h
  have key : B (FK e) *ᵥ v c x = B (FL e) *ᵥ v c x := by
    rcases hx with rfl | rfl
    · exact (spl2_vx hB e).1
    · exact (spl2_vx hB e).2
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key
  · exact key.symm

/-- Gradients agree at a vertex across all faces containing it. -/
lemma spl2_around {B : Fin 20 → Matrix (Fin 3) (Fin 3) ℝ} (hB : B ∈ Spl2 c) {x : Fin 12}
    {f f' : Fin 20} (hf : inF (faceAt f) x = true) (hf' : inF (faceAt f') x = true) :
    B f *ᵥ v c x = B f' *ᵥ v c x := by
  rcases link x f f' hf hf' with rfl | h | ⟨f1, h1, h2⟩
  · rfl
  · exact spl2_R hB h
  · exact (spl2_R hB h1).trans (spl2_R hB h2)

end Deg2

/-- Spline ↦ vertex gradients. -/
noncomputable def toG2 : (Fin 20 → Matrix (Fin 3) (Fin 3) ℝ) →ₗ[ℝ] (Fin 12 → Fin 3 → ℝ) where
  toFun B := fun x => B (F0 x) *ᵥ v c x
  map_add' B B' := by funext x; simp [add_mulVec]
  map_smul' r B := by funext x; simp [smul_mulVec]

lemma toG2_mem {B : Fin 20 → Matrix (Fin 3) (Fin 3) ℝ} (hB : B ∈ Spl2 c) : toG2 c B ∈ Sys1 c := by
  rw [mem_Sys1]
  intro e
  have he := edge_faces e
  simp only [toG2, LinearMap.coe_mk, AddHom.coe_mk]
  rw [spl2_around hB (F0_spec (ei e)) he.1, spl2_around hB (F0_spec (ej e)) he.2.1]
  rw [dotProduct_comm, dotProduct_comm (B (FK e) *ᵥ v c (ej e))]
  exact sym_dot (hB.1 (FK e)) _ _

/-- The piece on face `f` with prescribed gradients `g` at its vertices. -/
noncomputable def build2 (g : Fin 12 → Fin 3 → ℝ) (f : Fin 20) : Matrix (Fin 3) (Fin 3) ℝ :=
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r => v c (fw f r)
  let N := (Mᵀ)⁻¹
  Nᵀ * (Matrix.of fun r s => g (fw f r) ⬝ᵥ v c (fw f s)) * N

lemma face_adj : ∀ f : Fin 20, ∀ r s : Fin 3, r ≠ s → adj (fw f r) (fw f s) := by
  decide +kernel

section Build2

variable {c}
variable (hc : c ∈ interior (convexHull ℝ (Set.range p)))
include hc

lemma M_det (f : Fin 20) : IsUnit (Matrix.of fun r => v c (fw f r))ᵀ.det := by
  rw [det_transpose, isUnit_iff_ne_zero]
  have h := face_det c hc f
  have e : (Matrix.of fun r => v c (fw f r)) = Matrix.of ![v c (fa f), v c (fb f), v c (fd f)] := by
    ext r s; fin_cases r <;> rfl
  rw [e]; exact h

lemma build2_spec {g : Fin 12 → Fin 3 → ℝ} (hg : g ∈ Sys1 c) (f : Fin 20) :
    (build2 c g f)ᵀ = build2 c g f ∧ ∀ r, build2 c g f *ᵥ v c (fw f r) = g (fw f r) := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r => v c (fw f r) with hM
  set S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r s => g (fw f r) ⬝ᵥ v c (fw f s) with hS
  have hu := M_det hc f
  have hu' : IsUnit M.det := by rw [← det_transpose]; exact hu
  have hsym : ∀ r s, g (fw f r) ⬝ᵥ v c (fw f s) = g (fw f s) ⬝ᵥ v c (fw f r) := by
    intro r s
    by_cases hrs : r = s
    · rw [hrs]
    · obtain ⟨e, he⟩ := pair_edge _ _ (face_adj f r s hrs)
      have := (mem_Sys1 c g).mp hg e
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at this; exact this
      · rw [h1, h2] at this; exact this.symm
  have hSsym : Sᵀ = S := by
    ext r s
    simp only [hS, transpose_apply, of_apply]
    exact hsym s r
  have hb : build2 c g f = ((Mᵀ)⁻¹)ᵀ * S * (Mᵀ)⁻¹ := rfl
  refine ⟨?_, fun r => ?_⟩
  · rw [hb, transpose_mul, transpose_mul, transpose_transpose, hSsym, Matrix.mul_assoc]
  · have hv : v c (fw f r) = Mᵀ *ᵥ Pi.single r 1 := by
      ext i; simp [hM, mulVec, dotProduct, Pi.single_apply]
    have hNt : ((Mᵀ)⁻¹)ᵀ = M⁻¹ := by rw [transpose_nonsing_inv, transpose_transpose]
    have hcol : S *ᵥ Pi.single r 1 = M *ᵥ g (fw f r) := by
      ext s
      have e1 : (S *ᵥ Pi.single r 1) s = S s r := by simp [mulVec, dotProduct, Pi.single_apply]
      have e2 : (M *ᵥ g (fw f r)) s = v c (fw f s) ⬝ᵥ g (fw f r) := by simp [hM, mulVec]
      rw [e1, e2, dotProduct_comm]
      simp only [hS, of_apply]
      exact hsym s r
    rw [hb, hv, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one,
      ← mulVec_mulVec, hcol, mulVec_mulVec, hNt, nonsing_inv_mul _ hu', one_mulVec]

lemma build2_at {g : Fin 12 → Fin 3 → ℝ} (hg : g ∈ Sys1 c) (f : Fin 20) (x : Fin 12)
    (hx : inF (faceAt f) x = true) : build2 c g f *ᵥ v c x = g x := by
  obtain ⟨r, rfl⟩ := (inF_iff f x).mp hx
  exact (build2_spec hc hg f).2 r

lemma build2_mem {g : Fin 12 → Fin 3 → ℝ} (hg : g ∈ Sys1 c) : build2 c g ∈ Spl2 c := by
  refine ⟨fun f => (build2_spec hc hg f).1, fun e s t => ?_⟩
  have he := edge_faces e
  have hD : (build2 c g (FK e) - build2 c g (FL e)) *ᵥ (s • v c (ei e) + t • v c (ej e)) = 0 := by
    rw [sub_mulVec, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul,
      build2_at hc hg _ _ he.1, build2_at hc hg _ _ he.2.1, build2_at hc hg _ _ he.2.2.1,
      build2_at hc hg _ _ he.2.2.2, sub_self]
  exact ⟨by rw [Q2, hD, dotProduct_zero], hD⟩

lemma face_basis_zero (f : Fin 20) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ r, B *ᵥ v c (fw f r) = 0) : B = 0 := by
  have hdet : det3 (v c (fw f 0)) (v c (fw f 1)) (v c (fw f 2)) ≠ 0 := face_det c hc f
  ext a b
  have := vanish3 hdet ((LinearMap.proj a).comp (Matrix.mulVecLin B))
    (by simp [h 0]) (by simp [h 1]) (by simp [h 2]) (Pi.single b 1)
  simpa [mulVec_single_one] using this

end Build2

/-- Splines ↦ solutions of (1). -/
noncomputable def toSys1 : Spl2 c →ₗ[ℝ] Sys1 c :=
  LinearMap.codRestrict (Sys1 c) ((toG2 c).comp (Spl2 c).subtype) (fun B => toG2_mem c B.2)

theorem toSys1_bijective (hc : c ∈ interior (convexHull ℝ (Set.range p))) :
    Function.Bijective (toSys1 c) := by
  constructor
  · intro B B' h
    have h' : toG2 c (B.1 - B'.1) = 0 := by
      have := congrArg Subtype.val h
      simp only [toSys1, LinearMap.codRestrict_apply, LinearMap.comp_apply,
        Submodule.subtype_apply] at this
      rw [map_sub, this, sub_self]
    have hm : B.1 - B'.1 ∈ Spl2 c := (Spl2 c).sub_mem B.2 B'.2
    apply Subtype.ext
    rw [← sub_eq_zero]
    funext f
    refine face_basis_zero hc f _ fun r => ?_
    have hx : inF (faceAt f) (fw f r) = true := (inF_iff f _).mpr ⟨r, rfl⟩
    rw [spl2_around hm hx (F0_spec (fw f r))]
    exact congrFun h' (fw f r)
  · intro g
    refine ⟨⟨build2 c g.1, build2_mem hc g.2⟩, Subtype.ext ?_⟩
    funext x
    simp only [toSys1, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      toG2, LinearMap.coe_mk, AddHom.coe_mk]
    exact build2_at hc g.2 _ x (F0_spec x)

/-! ### `dim Sys1 = 36 − 27`, via the row dependencies `SolC` -/

/-- Indicator of the ordered pair `(i, j)` for edge `e`. -/
def ind (e : Fin 30) (i j : Fin 12) : ℝ := if ei e = i ∧ ej e = j then 1 else 0

lemma uniq : ∀ i j : Fin 12, adj i j → ∃ e : Fin 30, ((ei e = i ∧ ej e = j) ∨ (ei e = j ∧ ej e = i)) ∧
    ∀ e', e' ≠ e → ¬(ei e' = i ∧ ej e' = j) ∧ ¬(ei e' = j ∧ ej e' = i) := by decide +kernel

lemma count : ∀ i j : Fin 12, (∑ e : Fin 30, ((if ei e = i ∧ ej e = j then 1 else 0) +
    (if ei e = j ∧ ej e = i then 1 else 0)) : ℕ) = if adj i j then 1 else 0 := by decide +kernel

lemma ij_ne (e : Fin 30) : ei e ≠ ej e := (table_spec e).2.2.2.2.2.2.1

lemma adj_ne {i j : Fin 12} (h : adj i j) : i ≠ j := by
  rintro rfl; unfold adj at h; rw [dot_self] at h; simp at h

lemma adj_sym {i j : Fin 12} (h : adj i j) : adj j i := by
  unfold adj at *; rw [dot_symm]; exact h

/-- Sum over ordered adjacent pairs = sum over edges, both orientations. -/
lemma reindex (F : Fin 12 → Fin 12 → ℝ) (hF : ∀ i j, ¬ adj i j → F i j = 0) :
    ∑ i, ∑ j, F i j = ∑ e, (F (ei e) (ej e) + F (ej e) (ei e)) := by
  have h1 : ∀ i j, F i j = ∑ e, (ind e i j + ind e j i) * F i j := by
    intro i j
    rw [← Finset.sum_mul]
    have hcR : (∑ e, (ind e i j + ind e j i)) = if adj i j then 1 else 0 := by
      have := congrArg (Nat.cast : ℕ → ℝ) (count i j)
      push_cast at this
      simpa [ind] using this
    rw [hcR]
    split_ifs with h
    · ring
    · rw [hF i j h]; ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [add_mul, Finset.sum_add_distrib, ind, ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq]

lemma phi_sum (φ' : Module.Dual ℝ (Fin 30 → ℝ)) (y : Fin 30 → ℝ) :
    φ' y = ∑ e, y e * φ' (Pi.single e 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ φ' y]
  refine Finset.sum_congr rfl fun e _ => ?_
  have : (fun j => if e = j then (1 : ℝ) else 0) = Pi.single e 1 := by
    funext j; simp [Pi.single_apply, eq_comm]
  rw [this, smul_eq_mul]

/-- `w_ij = ∑_e λ_e (ind e i j − ind e j i)`. -/
noncomputable def toW (lam : Fin 30 → ℝ) : Fin 12 → Fin 12 → ℝ :=
  fun i j => ∑ e, lam e * (ind e i j - ind e j i)

lemma toW_edge (lam : Fin 30 → ℝ) (e : Fin 30) : toW lam (ei e) (ej e) = lam e := by
  unfold toW
  rw [Finset.sum_eq_single e]
  · simp [ind, ij_ne e, (ij_ne e).symm]
  · intro e' _ he'
    obtain ⟨e0, h0, hu⟩ := uniq (ei e) (ej e) (adj_ij e)
    have hee : e = e0 := by
      by_contra hne
      exact (hu e hne).1 ⟨rfl, rfl⟩
    subst hee
    obtain ⟨a, b⟩ := hu e' he'
    simp [ind, a, b]
  · simp

lemma toW_off (lam : Fin 30 → ℝ) {i j : Fin 12} (h : ¬ adj i j) : toW lam i j = 0 := by
  unfold toW
  refine Finset.sum_eq_zero fun e _ => ?_
  have a : ¬(ei e = i ∧ ej e = j) := fun ⟨h1, h2⟩ => h (h1 ▸ h2 ▸ adj_ij e)
  have b : ¬(ei e = j ∧ ej e = i) := fun ⟨h1, h2⟩ => h (adj_sym (h1 ▸ h2 ▸ adj_ij e))
  simp [ind, a, b]

lemma toW_anti (lam : Fin 30 → ℝ) (i j : Fin 12) : toW lam i j = -toW lam j i := by
  unfold toW
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- `x · ∑_j w_ij v_j` is `Agrad` applied to the gradient `x` at `i` and `0` elsewhere. -/
lemma toW_dot (lam : Fin 30 → ℝ) (i : Fin 12) (x : Fin 3 → ℝ) :
    x ⬝ᵥ ∑ j, toW lam i j • v c j =
      ∑ e, (Agrad c (fun m => if m = i then x else 0)) e * lam e := by
  rw [dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, toW, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Agrad, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ind, ite_and, mul_ite, ite_mul, mul_one,
    mul_zero, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases h1 : ei e = i <;> by_cases h2 : ej e = i <;> simp [h1, h2, dotProduct_comm] <;> ring

/-- Row dependencies of (1) ↦ `SolC`. -/
noncomputable def depMap : LinearMap.ker (Agrad c).dualMap →ₗ[ℝ] (Fin 12 → Fin 12 → ℝ) where
  toFun φ' := toW (fun e => φ'.1 (Pi.single e 1))
  map_add' a b := by funext i j; simp [toW, add_mul, Finset.sum_add_distrib]
  map_smul' r a := by funext i j; simp [toW, Finset.mul_sum, mul_assoc]

lemma depMap_mem (φ' : LinearMap.ker (Agrad c).dualMap) : depMap c φ' ∈ IcoConjugate.SolC c := by
  have hker := LinearMap.mem_ker.mp φ'.2
  have hφ : ∀ g, φ'.1 (Agrad c g) = 0 := fun g => by
    have := LinearMap.congr_fun hker g
    rw [LinearMap.dualMap_apply, LinearMap.zero_apply] at this
    exact this
  have hd : (depMap c φ' : Fin 12 → Fin 12 → ℝ) = toW (fun e => φ'.1 (Pi.single e 1)) := rfl
  rw [hd]
  refine ⟨fun i j => toW_anti _ i j, fun i j h => toW_off _ h, fun i => ?_⟩
  have hv : ∀ j, p j - c = v c j := fun j => rfl
  simp only [hv]
  set V := ∑ j, toW (fun e => φ'.1 (Pi.single e 1)) i j • v c j
  have hx : ∀ x, x ⬝ᵥ V = 0 := fun x => by
    rw [toW_dot, ← hφ (fun m => if m = i then x else 0), phi_sum]
  exact dotProduct_self_eq_zero.mp (hx V)

noncomputable def depEquiv :
    LinearMap.ker (Agrad c).dualMap ≃ₗ[ℝ] IcoConjugate.SolC c :=
  LinearEquiv.ofBijective (LinearMap.codRestrict _ (depMap c) (depMap_mem c)) (by
    constructor
    · intro a b h
      have hab : ∀ e, a.1 (Pi.single e 1) = b.1 (Pi.single e 1) := fun e => by
        have := congrArg (fun w => w.1 (ei e) (ej e)) h
        simpa [depMap, toW_edge] using this
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      rw [phi_sum, phi_sum b.1]
      simp [hab]
    · intro w
      obtain ⟨h1, h2, h3⟩ := w.2
      let φ' : Module.Dual ℝ (Fin 30 → ℝ) := ∑ e, w.1 (ei e) (ej e) • LinearMap.proj e
      have hφe : ∀ e, φ' (Pi.single e 1) = w.1 (ei e) (ej e) := fun e => by
        simp [φ', Pi.single_apply]
      have hmem : φ' ∈ LinearMap.ker (Agrad c).dualMap := by
        rw [LinearMap.mem_ker]
        apply LinearMap.ext
        intro g
        simp only [LinearMap.dualMap_apply, LinearMap.zero_apply]
        rw [phi_sum]
        simp only [hφe]
        have hre := reindex (fun i j => w.1 i j * (g i ⬝ᵥ v c j)) (fun i j h => by
          rw [h2 i j h, zero_mul])
        have hlhs : ∑ e, Agrad c g e * w.1 (ei e) (ej e) =
            ∑ e, (w.1 (ei e) (ej e) * (g (ei e) ⬝ᵥ v c (ej e)) +
              w.1 (ej e) (ei e) * (g (ej e) ⬝ᵥ v c (ei e))) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [Agrad, LinearMap.coe_mk, AddHom.coe_mk]
          rw [h1 (ej e) (ei e)]; ring
        rw [hlhs, ← hre]
        have : ∀ i, ∑ j, w.1 i j * (g i ⬝ᵥ v c j) = g i ⬝ᵥ ∑ j, w.1 i j • v c j := fun i => by
          rw [dotProduct_sum]; exact Finset.sum_congr rfl fun j _ => by rw [dotProduct_smul, smul_eq_mul]
        simp only [this]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hv : ∀ j, v c j = p j - c := fun j => rfl
        simp only [hv, h3 i, dotProduct_zero]
      refine ⟨⟨φ', hmem⟩, Subtype.ext ?_⟩
      funext i j
      simp only [LinearMap.codRestrict_apply, depMap, LinearMap.coe_mk, AddHom.coe_mk, hφe]
      by_cases ha : adj i j
      · obtain ⟨e0, h0, hu⟩ := uniq i j ha
        unfold toW
        rw [Finset.sum_eq_single e0]
        · rcases h0 with ⟨a, b⟩ | ⟨a, b⟩
          · simp [ind, a, b, adj_ne ha, (adj_ne ha).symm]
          · simp [ind, a, b, h1 j i, adj_ne ha, (adj_ne ha).symm]
        · intro e' _ he'
          obtain ⟨a, b⟩ := hu e' he'
          simp [ind, a, b]
        · simp
      · rw [toW_off _ ha, h2 i j ha])

theorem finrank_Sys1 (hc : c ∈ interior (convexHull ℝ (Set.range p))) : finrank ℝ (Sys1 c) = 9 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Agrad c)
  have h2 := LinearMap.finrank_range_add_finrank_ker (Agrad c).dualMap
  have h3 := LinearMap.finrank_range_dualMap_eq_finrank_range (Agrad c)
  have h4 : finrank ℝ (Module.Dual ℝ (Fin 30 → ℝ)) = 30 := by
    rw [Subspace.dual_finrank_eq]; simp
  have h5 : finrank ℝ (Fin 12 → Fin 3 → ℝ) = 36 := by
    rw [Module.finrank_pi_fintype]; simp
  have h6 : finrank ℝ (LinearMap.ker (Agrad c).dualMap) = 3 := by
    rw [(depEquiv c).finrank_eq]; exact IcoConjugate.finrank_solC c hc
  rw [h4] at h2; rw [h5] at h1
  show finrank ℝ (LinearMap.ker (Agrad c)) = 9
  omega

/-- **Degree 2.** The homogeneous quadratic `C¹` splines on `Δ_c` form a 9-dimensional space:
the 6 global quadratics and 3 extra modes. -/
theorem finrank_Spl2 (hc : c ∈ interior (convexHull ℝ (Set.range p))) : finrank ℝ (Spl2 c) = 9 := by
  rw [(LinearEquiv.ofBijective _ (toSys1_bijective c hc)).finrank_eq, finrank_Sys1 c hc]



/-! ## Degree 3 -/

/-- Trilinear evaluation of a coefficient tensor. -/
def tri (T : Fin 3 → Fin 3 → Fin 3 → ℝ) (x y z : Fin 3 → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ d, T a b d * x a * y b * z d

/-- Symmetric tensors (all permutations of the indices). -/
def Sym3 (T : Fin 3 → Fin 3 → Fin 3 → ℝ) : Prop := ∀ a b d, T a b d = T b a d ∧ T a b d = T a d b

/-- The cubic piece `X ↦ T(X, X, X)` and its gradient `3 T(X, X, -)`. -/
def K3 (T : Fin 3 → Fin 3 → Fin 3 → ℝ) (X : Fin 3 → ℝ) : ℝ := tri T X X X
def grad3 (T : Fin 3 → Fin 3 → Fin 3 → ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun d => 3 * tri T X X (Pi.single d 1)

section Tri

variable (T T' : Fin 3 → Fin 3 → Fin 3 → ℝ) (x x' y y' z z' : Fin 3 → ℝ) (r : ℝ)

lemma tri_add1 : tri T (x + x') y z = tri T x y z + tri T x' y z := by
  simp only [tri, Fin.sum_univ_three, Pi.add_apply]; ring
lemma tri_add2 : tri T x (y + y') z = tri T x y z + tri T x y' z := by
  simp only [tri, Fin.sum_univ_three, Pi.add_apply]; ring
lemma tri_add3 : tri T x y (z + z') = tri T x y z + tri T x y z' := by
  simp only [tri, Fin.sum_univ_three, Pi.add_apply]; ring
lemma tri_smul1 : tri T (r • x) y z = r * tri T x y z := by
  simp only [tri, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
lemma tri_smul2 : tri T x (r • y) z = r * tri T x y z := by
  simp only [tri, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
lemma tri_smul3 : tri T x y (r • z) = r * tri T x y z := by
  simp only [tri, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
lemma tri_tadd : tri (T + T') x y z = tri T x y z + tri T' x y z := by
  simp only [tri, Fin.sum_univ_three, Pi.add_apply]; ring
lemma tri_tsub : tri (T - T') x y z = tri T x y z - tri T' x y z := by
  simp only [tri, Fin.sum_univ_three, Pi.sub_apply]; ring
lemma tri_tsmul : tri (r • T) x y z = r * tri T x y z := by
  simp only [tri, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring

lemma tri_single (a b d : Fin 3) :
    tri T (Pi.single a 1) (Pi.single b 1) (Pi.single d 1) = T a b d := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp [tri, Fin.sum_univ_three]

lemma gvec_dot : (fun d => tri T x y (Pi.single d 1)) ⬝ᵥ z = tri T x y z := by
  simp only [dotProduct, tri, Fin.sum_univ_three]
  simp; ring

variable {T}

lemma tri_swap12 (hT : Sym3 T) : tri T x y z = tri T y x z := by
  unfold tri
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => ?_
  rw [(hT b a d).1]; ring

lemma tri_swap23 (hT : Sym3 T) : tri T x y z = tri T x z y := by
  unfold tri
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  rw [(hT a d b).2]; ring

end Tri

/-- The third slot as a linear functional. -/
def triL (T : Fin 3 → Fin 3 → Fin 3 → ℝ) (x y : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun z := tri T x y z
  map_add' z z' := tri_add3 T x y z z'
  map_smul' r z := tri_smul3 T x y z r

lemma sym3_sub {T T' : Fin 3 → Fin 3 → Fin 3 → ℝ} (h : Sym3 T) (h' : Sym3 T') : Sym3 (T - T') := by
  intro a b d
  simp only [Pi.sub_apply]
  exact ⟨by rw [(h a b d).1, (h' a b d).1], by rw [(h a b d).2, (h' a b d).2]⟩

/-- The gradient of `K3 T` at `X` is `grad3 T X`: derivative along every line. -/
theorem cub_deriv {T : Fin 3 → Fin 3 → Fin 3 → ℝ} (hT : Sym3 T) (X h : Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ => K3 T (X + s • h)) (grad3 T X ⬝ᵥ h) 0 := by
  have s1 := tri_swap23 X h X hT
  have s2 := tri_swap12 h X X hT
  have s3 := tri_swap12 h X h hT
  have s4 := tri_swap23 h h X hT
  have e : (fun s : ℝ => K3 T (X + s • h)) = fun s =>
      K3 T X + s * (3 * tri T X X h) + s ^ 2 * (3 * tri T X h h) + s ^ 3 * K3 T h := by
    funext s
    simp only [K3, tri_add1, tri_add2, tri_add3, tri_smul1, tri_smul2, tri_smul3]
    linear_combination s * s1 + s * (s2 + s1) + s ^ 2 * s3 + s ^ 2 * (s4 + s3)
  have hg : grad3 T X ⬝ᵥ h = 3 * tri T X X h := by
    rw [show grad3 T X = fun d => 3 * tri T X X (Pi.single d 1) from rfl]
    have := gvec_dot T X X h
    simp only [dotProduct] at this ⊢
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, hg]
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (3 * tri T X X h)).const_add (K3 T X)
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (3 * tri T X h h)
  have h3 := (hasDerivAt_pow 3 (0 : ℝ)).mul_const (K3 T h)
  convert (h1.add h2).add h3 using 1
  · funext s; simp
  · simp

/-- Homogeneous cubic `C¹` splines on `Δ_c`. -/
def Spl3 : Submodule ℝ (Fin 20 → Fin 3 → Fin 3 → Fin 3 → ℝ) where
  carrier := {T | (∀ f, Sym3 (T f)) ∧ ∀ e : Fin 30, ∀ s t : ℝ,
    K3 (T (FK e) - T (FL e)) (s • v c (ei e) + t • v c (ej e)) = 0 ∧
    grad3 (T (FK e) - T (FL e)) (s • v c (ei e) + t • v c (ej e)) = 0}
  add_mem' := by
    rintro T T' ⟨h1, h2⟩ ⟨g1, g2⟩
    refine ⟨fun f a b d => ?_, fun e s t => ?_⟩
    · simp only [Pi.add_apply]
      exact ⟨by rw [(h1 f a b d).1, (g1 f a b d).1], by rw [(h1 f a b d).2, (g1 f a b d).2]⟩
    have hd : (T + T') (FK e) - (T + T') (FL e) = (T (FK e) - T (FL e)) + (T' (FK e) - T' (FL e)) := by
      simp only [Pi.add_apply]; abel
    rw [hd]
    obtain ⟨a1, a2⟩ := h2 e s t
    obtain ⟨b1, b2⟩ := g2 e s t
    refine ⟨by rw [K3, tri_tadd]; rw [K3] at a1 b1; rw [a1, b1, add_zero], ?_⟩
    funext d
    have := congrFun a2 d; have := congrFun b2 d
    simp only [grad3, tri_tadd, Pi.zero_apply] at *
    linarith
  zero_mem' := by
    refine ⟨fun f a b d => by simp, fun e s t => ⟨?_, ?_⟩⟩
    · simp [K3, tri]
    · funext d; simp [grad3, tri]
  smul_mem' := by
    rintro r T ⟨h1, h2⟩
    refine ⟨fun f a b d => ?_, fun e s t => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨by rw [(h1 f a b d).1], by rw [(h1 f a b d).2]⟩
    have hd : (r • T) (FK e) - (r • T) (FL e) = r • (T (FK e) - T (FL e)) := by
      simp only [Pi.smul_apply, smul_sub]
    rw [hd]
    obtain ⟨a1, a2⟩ := h2 e s t
    refine ⟨by rw [K3, tri_tsmul]; rw [K3] at a1; rw [a1, mul_zero], ?_⟩
    funext d
    have := congrFun a2 d
    simp only [grad3, tri_tsmul, Pi.zero_apply] at *
    rw [mul_left_comm, this, mul_zero]

/-- The cubic edge system: the 30 functionals `IcoCubic.E`. -/
noncomputable def Lcub : ((Fin 12 → Fin 3 → ℝ) × (Fin 20 → ℝ)) →ₗ[ℝ] (Fin 30 → ℝ) where
  toFun gt := fun e => E c e gt.1 gt.2
  map_add' a b := by
    funext e; simp only [E, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_dotProduct]; ring
  map_smul' r a := by
    funext e
    simp only [E, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_dotProduct, smul_eq_mul,
      RingHom.id_apply]
    ring

noncomputable abbrev Sys3 : Submodule ℝ ((Fin 12 → Fin 3 → ℝ) × (Fin 20 → ℝ)) :=
  LinearMap.ker (Lcub c)

theorem finrank_Sys3 (hc : c ∈ interior (convexHull ℝ (Set.range p))) : finrank ℝ (Sys3 c) = 26 := by
  have hsurj : Function.Surjective (Lcub c) := by
    rw [← LinearMap.dualMap_injective_iff]
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ' hφ'
    have hlam := cubic_independent c hc (fun e => φ' (Pi.single e 1)) (fun g t => by
      have := LinearMap.congr_fun hφ' (g, t)
      rw [LinearMap.dualMap_apply, LinearMap.zero_apply, phi_sum] at this
      rw [← this]
      exact Finset.sum_congr rfl fun e _ => by simp [Lcub, mul_comm])
    apply LinearMap.ext
    intro y
    rw [phi_sum, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun e _ => by simp [congrFun hlam e]
  have h1 := LinearMap.finrank_range_add_finrank_ker (Lcub c)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h1
  have h2 : finrank ℝ ((Fin 12 → Fin 3 → ℝ) × (Fin 20 → ℝ)) = 56 := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype]; simp
  have h3 : finrank ℝ (Fin 30 → ℝ) = 30 := by simp
  rw [h2, h3] at h1
  show finrank ℝ (LinearMap.ker (Lcub c)) = 26
  omega

/-! ### Consequences of the `C¹` conditions -/

section Deg3

variable {c}

lemma spl3_edge {T : Fin 20 → Fin 3 → Fin 3 → Fin 3 → ℝ} (hT : T ∈ Spl3 c) (e : Fin 30)
    (z : Fin 3 → ℝ) :
    tri (T (FK e) - T (FL e)) (v c (ei e)) (v c (ei e)) z = 0 ∧
    tri (T (FK e) - T (FL e)) (v c (ej e)) (v c (ej e)) z = 0 ∧
    tri (T (FK e) - T (FL e)) (v c (ei e)) (v c (ej e)) z = 0 := by
  have hS := sym3_sub (hT.1 (FK e)) (hT.1 (FL e))
  set D := T (FK e) - T (FL e)
  have g0 : ∀ X, grad3 D X = 0 → ∀ z, tri D X X z = 0 := by
    intro X h z
    have hz := gvec_dot D X X z
    have : (fun d => tri D X X (Pi.single d 1)) = 0 := by
      funext d; have := congrFun h d; simp only [grad3, Pi.zero_apply] at this; simp; linarith
    rw [this, zero_dotProduct] at hz
    exact hz.symm
  have a := g0 _ (hT.2 e 1 0).2
  have b := g0 _ (hT.2 e 0 1).2
  have ab := g0 _ (hT.2 e 1 1).2
  simp only [one_smul, zero_smul, add_zero, zero_add] at a b ab
  refine ⟨a z, b z, ?_⟩
  have := ab z
  rw [tri_add1, tri_add2, tri_add2, a z, b z, tri_swap12 (v c (ej e)) (v c (ei e)) z hS] at this
  linarith

lemma spl3_R {T : Fin 20 → Fin 3 → Fin 3 → Fin 3 → ℝ} (hT : T ∈ Spl3 c) {x : Fin 12}
    {f f' : Fin 20} (h : R x f f') (z : Fin 3 → ℝ) :
    tri (T f) (v c x) (v c x) z = tri (T f') (v c x) (v c x) z := by
  obtain ⟨e, hx, hf⟩ := h
  have key : tri (T (FK e)) (v c x) (v c x) z = tri (T (FL e)) (v c x) (v c x) z := by
    have h3 := spl3_edge hT e z
    rcases hx with rfl | rfl
    · have := h3.1; rw [tri_tsub] at this; linarith
    · have := h3.2.1; rw [tri_tsub] at this; linarith
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key
  · exact key.symm

lemma spl3_around {T : Fin 20 → Fin 3 → Fin 3 → Fin 3 → ℝ} (hT : T ∈ Spl3 c) {x : Fin 12}
    {f f' : Fin 20} (hf : inF (faceAt f) x = true) (hf' : inF (faceAt f') x = true)
    (z : Fin 3 → ℝ) : tri (T f) (v c x) (v c x) z = tri (T f') (v c x) (v c x) z := by
  rcases link x f f' hf hf' with rfl | h | ⟨f1, h1, h2⟩
  · rfl
  · exact spl3_R hT h z
  · exact (spl3_R hT h1 z).trans (spl3_R hT h2 z)

end Deg3

/-! ### Faces as ordered triples -/

def perm3 (x y z : Fin 12) (F : Fin 12 × Fin 12 × Fin 12) : Prop :=
  (x = F.1 ∧ y = F.2.1 ∧ z = F.2.2) ∨ (x = F.1 ∧ y = F.2.2 ∧ z = F.2.1) ∨
  (x = F.2.1 ∧ y = F.1 ∧ z = F.2.2) ∨ (x = F.2.1 ∧ y = F.2.2 ∧ z = F.1) ∨
  (x = F.2.2 ∧ y = F.1 ∧ z = F.2.1) ∨ (x = F.2.2 ∧ y = F.2.1 ∧ z = F.1)

instance (x y z : Fin 12) (F : Fin 12 × Fin 12 × Fin 12) : Decidable (perm3 x y z F) := by
  unfold perm3; infer_instance

lemma permK : ∀ e : Fin 30, perm3 (ei e) (ej e) (ek e) (faceAt (FK e)) ∧
    perm3 (ei e) (ej e) (el e) (faceAt (FL e)) := by decide +kernel

lemma tri_perm {T : Fin 3 → Fin 3 → Fin 3 → ℝ} (hT : Sym3 T) {x y z : Fin 12}
    {F : Fin 12 × Fin 12 × Fin 12} (h : perm3 x y z F) :
    tri T (v c x) (v c y) (v c z) = tri T (v c F.1) (v c F.2.1) (v c F.2.2) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rfl
  · exact tri_swap23 _ _ _ hT
  · exact tri_swap12 _ _ _ hT
  · rw [tri_swap23 _ _ _ hT, tri_swap12 _ _ _ hT]
  · rw [tri_swap12 _ _ _ hT, tri_swap23 _ _ _ hT]
  · rw [tri_swap12 _ _ _ hT, tri_swap23 _ _ _ hT, tri_swap12 _ _ _ hT]

/-! ### Splines ↦ `(g, t)` -/

noncomputable def toGT : (Fin 20 → Fin 3 → Fin 3 → Fin 3 → ℝ) →ₗ[ℝ]
    ((Fin 12 → Fin 3 → ℝ) × (Fin 20 → ℝ)) where
  toFun T := (fun x d => tri (T (F0 x)) (v c x) (v c x) (Pi.single d 1),
    fun f => tri (T f) (v c (fa f)) (v c (fb f)) (v c (fd f)))
  map_add' T T' := by ext <;> simp [tri_tadd]
  map_smul' r T := by ext <;> simp [tri_tsmul]

lemma toGT_g (T : Fin 20 → Fin 3 → Fin 3 → Fin 3 → ℝ) (x : Fin 12) (z : Fin 3 → ℝ) :
    (toGT c T).1 x ⬝ᵥ z = tri (T (F0 x)) (v c x) (v c x) z := gvec_dot _ _ _ _

lemma toGT_mem (hc : c ∈ interior (convexHull ℝ (Set.range p)))
    {T : Fin 20 → Fin 3 → Fin 3 → Fin 3 → ℝ} (hT : T ∈ Spl3 c) : toGT c T ∈ Sys3 c := by
  rw [LinearMap.mem_ker]
  funext e
  simp only [Lcub, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  have he := edge_faces e
  have hS := hT.1 (FK e)
  have hi : triL (T (FK e)) (v c (ei e)) (v c (ej e)) (v c (ei e)) =
      (toGT c T).1 (ei e) ⬝ᵥ v c (ej e) := by
    rw [toGT_g, spl3_around hT (F0_spec (ei e)) he.1]
    exact tri_swap23 _ _ _ hS
  have hj : triL (T (FK e)) (v c (ei e)) (v c (ej e)) (v c (ej e)) =
      (toGT c T).1 (ej e) ⬝ᵥ v c (ei e) := by
    rw [toGT_g, spl3_around hT (F0_spec (ej e)) he.2.1]
    show tri _ _ _ _ = _
    rw [tri_swap12 _ _ _ hS, tri_swap23 _ _ _ hS]
  have hk : triL (T (FK e)) (v c (ei e)) (v c (ej e)) (v c (ek e)) = (toGT c T).2 (FK e) := by
    show tri _ _ _ _ = _
    rw [tri_perm c hS (permK e).1]; rfl
  rw [← E_trilinear c e (D_ne c hc e) _ _ _ hi hj hk]
  show tri _ _ _ _ - tri _ _ _ _ = 0
  have h3 := (spl3_edge hT e (v c (el e))).2.2
  rw [tri_tsub, sub_eq_zero] at h3
  rw [h3, tri_perm c (hT.1 (FL e)) (permK e).2]
  exact sub_self _

/-! ### Injectivity: a spline with `g = 0`, `t = 0` vanishes -/

lemma face_cases (f : Fin 20) : ∀ r s u : Fin 3,
    (r = s ∨ r = u ∨ s = u) ∨ perm3 (fw f r) (fw f s) (fw f u) (faceAt f) := by
  intro r s u
  fin_cases r <;> fin_cases s <;> fin_cases u <;> simp [perm3, fw]

lemma toGT_inj (hc : c ∈ interior (convexHull ℝ (Set.range p)))
    {T : Fin 20 → Fin 3 → Fin 3 → Fin 3 → ℝ} (hT : T ∈ Spl3 c) (h0 : toGT c T = 0) : T = 0 := by
  funext f a b d
  have hS := hT.1 f
  have hdet : det3 (v c (fw f 0)) (v c (fw f 1)) (v c (fw f 2)) ≠ 0 := face_det c hc f
  have h1 : ∀ r z, tri (T f) (v c (fw f r)) (v c (fw f r)) z = 0 := by
    intro r z
    have hx : inF (faceAt f) (fw f r) = true := (inF_iff f _).mpr ⟨r, rfl⟩
    rw [spl3_around hT hx (F0_spec _), ← toGT_g, congrArg Prod.fst h0]
    simp
  have ht : tri (T f) (v c (fa f)) (v c (fb f)) (v c (fd f)) = 0 := by
    have := congrFun (congrArg Prod.snd h0) f
    simpa [toGT] using this
  have h2v : ∀ r s u, tri (T f) (v c (fw f r)) (v c (fw f s)) (v c (fw f u)) = 0 := by
    intro r s u
    rcases face_cases f r s u with (hrs | hru | hsu) | hp
    · rw [hrs]; exact h1 _ _
    · rw [tri_swap23 _ _ _ hS, ← hru]; exact h1 _ _
    · rw [tri_swap12 _ _ _ hS, tri_swap23 _ _ _ hS, ← hsu]; exact h1 _ _
    · rw [tri_perm c hS hp]; exact ht
  have h2 : ∀ r s z, tri (T f) (v c (fw f r)) (v c (fw f s)) z = 0 := fun r s z =>
    vanish3 hdet (triL (T f) _ _) (h2v r s 0) (h2v r s 1) (h2v r s 2) z
  have h3 : ∀ r y z, tri (T f) (v c (fw f r)) y z = 0 := by
    intro r y z
    rw [tri_swap23 _ _ _ hS]
    refine vanish3 hdet (triL (T f) _ z) ?_ ?_ ?_ y <;>
    · show tri _ _ _ _ = 0
      rw [tri_swap23 _ _ _ hS]; exact h2 _ _ _
  have h4 : ∀ x y z, tri (T f) x y z = 0 := by
    intro x y z
    rw [tri_swap12 _ _ _ hS, tri_swap23 _ _ _ hS]
    refine vanish3 hdet (triL (T f) y z) ?_ ?_ ?_ x <;>
    · show tri _ _ _ _ = 0
      rw [tri_swap23 _ _ _ hS, tri_swap12 _ _ _ hS]; exact h3 _ _ _
  rw [← tri_single (T f) a b d]
  exact h4 _ _ _

/-! ### The inverse: a tensor with prescribed values on the face basis -/

/-- The ten values on the basis `v_{w0}, v_{w1}, v_{w2}`: by the multiset of indices. -/
noncomputable def S3 (g : Fin 12 → Fin 3 → ℝ) (t : Fin 20 → ℝ) (f : Fin 20) (r s u : Fin 3) : ℝ :=
  if r = s then g (fw f r) ⬝ᵥ v c (fw f u)
  else if r = u then g (fw f r) ⬝ᵥ v c (fw f s)
  else if s = u then g (fw f s) ⬝ᵥ v c (fw f r)
  else t f

lemma S3_sym (g : Fin 12 → Fin 3 → ℝ) (t : Fin 20 → ℝ) (f : Fin 20) : Sym3 (S3 c g t f) := by
  intro r s u
  fin_cases r <;> fin_cases s <;> fin_cases u <;> simp [S3]

/-- Change of basis: `T_{abd} = ∑ S_{rsu} N_{ra} N_{sb} N_{ud}`. -/
def recon (S : Fin 3 → Fin 3 → Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) :
    Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun a b d => ∑ r, ∑ s, ∑ u, S r s u * N r a * N s b * N u d

lemma tri_recon (S : Fin 3 → Fin 3 → Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) (x y z : Fin 3 → ℝ) :
    tri (recon S N) x y z =
      ∑ r, ∑ s, ∑ u, S r s u * (N *ᵥ x) r * (N *ᵥ y) s * (N *ᵥ z) u := by
  simp only [tri, recon, mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma recon_sym {S : Fin 3 → Fin 3 → Fin 3 → ℝ} (hS : Sym3 S) (N : Matrix (Fin 3) (Fin 3) ℝ) :
    Sym3 (recon S N) := by
  intro a b d
  constructor
  · unfold recon
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun u _ => ?_
    rw [(hS s r u).1]; ring
  · unfold recon
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => ?_
    rw [(hS r u s).2]; ring

noncomputable def faceN (f : Fin 20) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((Matrix.of fun r => v c (fw f r))ᵀ)⁻¹

noncomputable def build3 (g : Fin 12 → Fin 3 → ℝ) (t : Fin 20 → ℝ) (f : Fin 20) :
    Fin 3 → Fin 3 → Fin 3 → ℝ :=
  recon (S3 c g t f) (faceN c f)

lemma expand2 {D : Fin 3 → Fin 3 → Fin 3 → ℝ} (hD : Sym3 D) (a b : Fin 3 → ℝ)
    (haa : ∀ z, tri D a a z = 0) (hbb : ∀ z, tri D b b z = 0) (hab : ∀ z, tri D a b z = 0)
    (s t : ℝ) (z : Fin 3 → ℝ) : tri D (s • a + t • b) (s • a + t • b) z = 0 := by
  simp only [tri_add1, tri_add2, tri_smul1, tri_smul2]
  rw [tri_swap12 b a z hD, haa, hbb, hab]; ring

section Build3

variable {c}
variable (hc : c ∈ interior (convexHull ℝ (Set.range p)))
include hc

lemma faceN_v (f : Fin 20) (r : Fin 3) : faceN c f *ᵥ v c (fw f r) = Pi.single r 1 := by
  have hu := M_det hc f
  have hv : v c (fw f r) = (Matrix.of fun r => v c (fw f r))ᵀ *ᵥ Pi.single r 1 := by
    ext i; simp [mulVec, dotProduct, Pi.single_apply]
  rw [hv, faceN, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

lemma build3_basis (g : Fin 12 → Fin 3 → ℝ) (t : Fin 20 → ℝ) (f : Fin 20) (r s u : Fin 3) :
    tri (build3 c g t f) (v c (fw f r)) (v c (fw f s)) (v c (fw f u)) = S3 c g t f r s u := by
  rw [build3, tri_recon, faceN_v hc, faceN_v hc, faceN_v hc]
  simp [Pi.single_apply]

lemma build3_g (g : Fin 12 → Fin 3 → ℝ) (t : Fin 20 → ℝ) (f : Fin 20) (x : Fin 12)
    (hx : inF (faceAt f) x = true) (z : Fin 3 → ℝ) :
    tri (build3 c g t f) (v c x) (v c x) z = g x ⬝ᵥ z := by
  obtain ⟨r, rfl⟩ := (inF_iff f x).mp hx
  have hdet : det3 (v c (fw f 0)) (v c (fw f 1)) (v c (fw f 2)) ≠ 0 := face_det c hc f
  refine eq3 hdet (triL (build3 c g t f) _ _) (dotL (g (fw f r))) ?_ ?_ ?_ z <;>
  · simp only [triL, dotL, LinearMap.coe_mk, AddHom.coe_mk]
    rw [build3_basis hc]; simp [S3]

lemma build3_t (g : Fin 12 → Fin 3 → ℝ) (t : Fin 20 → ℝ) (f : Fin 20) :
    tri (build3 c g t f) (v c (fa f)) (v c (fb f)) (v c (fd f)) = t f := by
  have := build3_basis hc g t f 0 1 2
  simp [S3] at this
  exact this

lemma build3_mem {gt : (Fin 12 → Fin 3 → ℝ) × (Fin 20 → ℝ)} (hgt : gt ∈ Sys3 c) :
    build3 c gt.1 gt.2 ∈ Spl3 c := by
  obtain ⟨g, t⟩ := gt
  have hE : ∀ e, E c e g t = 0 := fun e => congrFun (LinearMap.mem_ker.mp hgt) e
  refine ⟨fun f => recon_sym (S3_sym c g t f) _, fun e s t' => ?_⟩
  have he := edge_faces e
  have hK : Sym3 (build3 c g t (FK e)) := recon_sym (S3_sym c g t (FK e)) _
  have hL : Sym3 (build3 c g t (FL e)) := recon_sym (S3_sym c g t (FL e)) _
  set TK := build3 c g t (FK e)
  set TL := build3 c g t (FL e)
  have hD := sym3_sub hK hL
  have hii : ∀ z, tri (TK - TL) (v c (ei e)) (v c (ei e)) z = 0 := fun z => by
    rw [tri_tsub, build3_g hc _ _ _ _ he.1, build3_g hc _ _ _ _ he.2.2.1, sub_self]
  have hjj : ∀ z, tri (TK - TL) (v c (ej e)) (v c (ej e)) z = 0 := fun z => by
    rw [tri_tsub, build3_g hc _ _ _ _ he.2.1, build3_g hc _ _ _ _ he.2.2.2, sub_self]
  have hij : ∀ z, tri (TK - TL) (v c (ei e)) (v c (ej e)) z = 0 := by
    intro z
    rw [tri_tsub, sub_eq_zero]
    obtain ⟨-, -, -, h3, h4, -⟩ := table_spec e
    have hdet := tri_ne c hc (adj_ij e) h3 h4
    have vi : ∀ T, Sym3 T → (∀ z, tri T (v c (ei e)) (v c (ei e)) z = g (ei e) ⬝ᵥ z) →
        tri T (v c (ei e)) (v c (ej e)) (v c (ei e)) = g (ei e) ⬝ᵥ v c (ej e) := by
      intro T hT h; rw [tri_swap23 _ _ _ hT, h]
    have vj : ∀ T, Sym3 T → (∀ z, tri T (v c (ej e)) (v c (ej e)) z = g (ej e) ⬝ᵥ z) →
        tri T (v c (ei e)) (v c (ej e)) (v c (ej e)) = g (ej e) ⬝ᵥ v c (ei e) := by
      intro T hT h; rw [tri_swap12 _ _ _ hT, tri_swap23 _ _ _ hT, h]
    have giK := build3_g hc g t (FK e) (ei e) he.1
    have gjK := build3_g hc g t (FK e) (ej e) he.2.1
    have giL := build3_g hc g t (FL e) (ei e) he.2.2.1
    have gjL := build3_g hc g t (FL e) (ej e) he.2.2.2
    have hkK : tri TK (v c (ei e)) (v c (ej e)) (v c (ek e)) = t (FK e) := by
      rw [tri_perm c hK (permK e).1]; exact build3_t hc g t (FK e)
    have hlL : tri TL (v c (ei e)) (v c (ej e)) (v c (el e)) = t (FL e) := by
      rw [tri_perm c hL (permK e).2]; exact build3_t hc g t (FL e)
    have hlK : tri TK (v c (ei e)) (v c (ej e)) (v c (el e)) = t (FL e) := by
      have := E_trilinear c e (D_ne c hc e) g t (triL TK (v c (ei e)) (v c (ej e)))
        (vi TK hK giK) (vj TK hK gjK) hkK
      rw [hE e, sub_eq_zero] at this
      exact this
    refine eq3 hdet (triL TK _ _) (triL TL _ _) ?_ ?_ ?_ z
    · show tri _ _ _ _ = tri _ _ _ _; rw [vi TK hK giK, vi TL hL giL]
    · show tri _ _ _ _ = tri _ _ _ _; rw [vj TK hK gjK, vj TL hL gjL]
    · show tri _ _ _ _ = tri _ _ _ _; rw [hlK, hlL]
  have hX := expand2 hD _ _ hii hjj hij s t'
  refine ⟨hX _, ?_⟩
  funext d
  simp only [grad3, hX, mul_zero, Pi.zero_apply]

end Build3

/-- Splines ↦ solutions of the cubic edge system. -/
noncomputable def toSys3 (hc : c ∈ interior (convexHull ℝ (Set.range p))) : Spl3 c →ₗ[ℝ] Sys3 c :=
  LinearMap.codRestrict (Sys3 c) ((toGT c).comp (Spl3 c).subtype) (fun T => toGT_mem c hc T.2)

theorem toSys3_bijective (hc : c ∈ interior (convexHull ℝ (Set.range p))) :
    Function.Bijective (toSys3 c hc) := by
  constructor
  · intro T T' h
    have h' : toGT c (T.1 - T'.1) = 0 := by
      have := congrArg Subtype.val h
      simp only [toSys3, LinearMap.codRestrict_apply, LinearMap.comp_apply,
        Submodule.subtype_apply] at this
      rw [map_sub, this, sub_self]
    apply Subtype.ext
    rw [← sub_eq_zero]
    exact toGT_inj c hc ((Spl3 c).sub_mem T.2 T'.2) h'
  · intro gt
    refine ⟨⟨build3 c gt.1.1 gt.1.2, build3_mem hc gt.2⟩, Subtype.ext ?_⟩
    simp only [toSys3, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      toGT, LinearMap.coe_mk, AddHom.coe_mk]
    ext x d
    · show tri (build3 c gt.1.1 gt.1.2 (F0 x)) (v c x) (v c x) (Pi.single d 1) = gt.1.1 x d
      rw [build3_g hc _ _ _ _ (F0_spec x), dotProduct_single, mul_one]
    · exact build3_t hc _ _ _

/-- **Degree 3.** The homogeneous cubic `C¹` splines on `Δ_c` form a 26-dimensional space:
the 10 global cubics and 16 more. -/
theorem finrank_Spl3 (hc : c ∈ interior (convexHull ℝ (Set.range p))) : finrank ℝ (Spl3 c) = 26 := by
  rw [(LinearEquiv.ofBijective _ (toSys3_bijective c hc)).finrank_eq, finrank_Sys3 c hc]

/-- info: 'IcoReduction.finrank_Spl2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finrank_Spl2

/-- info: 'IcoReduction.finrank_Spl3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finrank_Spl3

end IcoReduction
