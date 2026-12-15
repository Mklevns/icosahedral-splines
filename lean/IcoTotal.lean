import Mathlib
import IcoCommon
import IcoExceptional
import IcoConjugate
import IcoCubic
import IcoReduction

/-!
# The full spline spaces: `dim S¹₂(Δ_c) = 13` and `dim S¹₃(Δ_c) = 39`

`IcoReduction` computes the **homogeneous** `C¹` splines about the centre `c` (dimensions 9 and 26).
This file adds the homogeneous decomposition and obtains the dimensions of the full spaces
`S¹_d(Δ_c)` of `C¹` piecewise polynomials of degree `≤ d`, for `d = 2, 3` and every interior `c`.

**Pieces.** With `X = x − c`, every polynomial of degree `≤ 3` is uniquely
`a + L·X + X·BX + T(X,X,X)` with `B` symmetric and `T` a symmetric tensor. A piece is the quadruple
`(a, L, B, T)`, with value `val` and gradient `grd = L + 2BX + 3T(X,X,-)`. `piece_deriv` proves that
`grd` is the derivative along every line. Degree `≤ 2` pieces are the triples `(a, L, B)`.

**`C¹`.** `S1le3 c` (respectively `S1le2 c`) consists of piece families for which, across each of
the 30 interior faces, the two pieces have equal values **and** equal gradients on the face plane
`span{v_i, v_j}`.

**Decomposition.** Each face plane passes through `c`, so `X` on it implies `uX` on it. Evaluating
the value condition at `u = 0, 1, −1, 2` separates the four homogeneous parts (`separate`);
the gradient condition separates at `u = 0, 1, −1`. So each part is `C¹` on its own:
* the constants and the linear parts agree across every interior face, hence are global
  (the 20 faces are connected through interior faces: `conn`, decided);
* the quadratic and cubic parts lie in `Spl2 c` and `Spl3 c`.

This gives `S1le3 c ≃ₗ ℝ × ℝ³ × Spl2 c × Spl3 c` and `S1le2 c ≃ₗ ℝ × ℝ³ × Spl2 c`.

**Results.** `finrank_S1le2 : finrank ℝ (S1le2 c) = 13` and `finrank_S1le3 : finrank ℝ (S1le3 c) = 39`
for every `c` in the interior of the icosahedron.
-/

open Matrix Module Ico IcoExceptional IcoCubic IcoReduction
open scoped goldenRatio

namespace IcoTotal

/-! ## Connectivity of the faces -/

/-- Breadth-first depth from face 0 in the dual graph (untrusted table, checked by `conn`). -/
def dep : Fin 20 → ℕ := ![0, 1, 1, 2, 2, 1, 2, 2, 2, 2, 3, 3, 4, 3, 3, 4, 3, 3, 4, 5]

lemma conn : ∀ f : Fin 20, f ≠ 0 →
    ∃ e : Fin 30, (FK e = f ∧ dep (FL e) < dep f) ∨ (FL e = f ∧ dep (FK e) < dep f) := by
  decide +kernel

/-- A function on faces that agrees across every interior face is constant. -/
lemma all_eq {α : Type*} (x : Fin 20 → α) (h : ∀ e, x (FK e) = x (FL e)) (f : Fin 20) :
    x f = x 0 := by
  induction hn : dep f using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases hf : f = 0
    · rw [hf]
    · obtain ⟨e, he⟩ := conn f hf
      rcases he with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
      · rw [h e]; exact ih _ (hn ▸ hlt) _ rfl
      · rw [← h e]; exact ih _ (hn ▸ hlt) _ rfl

/-! ## Pieces of degree `≤ 3` -/

abbrev Piece3 := ℝ × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → Fin 3 → Fin 3 → ℝ)

/-- Value of the piece `a + L·X + X·BX + T(X,X,X)`. -/
def val (P : Piece3) (X : Fin 3 → ℝ) : ℝ := P.1 + P.2.1 ⬝ᵥ X + Q2 P.2.2.1 X + K3 P.2.2.2 X

/-- Its gradient `L + 2BX + 3T(X,X,-)`. -/
def grd (P : Piece3) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  P.2.1 + (2 : ℝ) • (P.2.2.1 *ᵥ X) + grad3 P.2.2.2 X

/-- `grd` is the derivative of `val` along every line. -/
theorem piece_deriv (P : Piece3) (hB : P.2.2.1ᵀ = P.2.2.1) (hT : Sym3 P.2.2.2) (X h : Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ => val P (X + s • h)) (grd P X ⬝ᵥ h) 0 := by
  have hL : HasDerivAt (fun s : ℝ => P.2.1 ⬝ᵥ (X + s • h)) (P.2.1 ⬝ᵥ h) 0 := by
    have e : (fun s : ℝ => P.2.1 ⬝ᵥ (X + s • h)) = fun s => P.2.1 ⬝ᵥ X + s * (P.2.1 ⬝ᵥ h) := by
      funext s; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (P.2.1 ⬝ᵥ h)).const_add (P.2.1 ⬝ᵥ X)
  have hQ := quad_deriv hB X h
  have hK := cub_deriv hT X h
  have hsum := ((hasDerivAt_const (0 : ℝ) P.1).add hL).add hQ |>.add hK
  convert hsum using 1
  · funext s; simp [val, add_assoc]
  · simp only [grd, add_dotProduct, zero_add]
    rw [dotProduct_comm (P.2.1), dotProduct_comm ((2 : ℝ) • _), dotProduct_comm (grad3 _ _)]

/-! ## Scaling and separation -/

lemma Q2_smul (B : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ) (X : Fin 3 → ℝ) :
    Q2 B (u • X) = u ^ 2 * Q2 B X := by
  simp only [Q2, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

lemma K3_smul (T : Fin 3 → Fin 3 → Fin 3 → ℝ) (u : ℝ) (X : Fin 3 → ℝ) :
    K3 T (u • X) = u ^ 3 * K3 T X := by
  simp only [K3, tri_smul1, tri_smul2, tri_smul3]; ring

lemma grad3_smul (T : Fin 3 → Fin 3 → Fin 3 → ℝ) (u : ℝ) (X : Fin 3 → ℝ) :
    grad3 T (u • X) = u ^ 2 • grad3 T X := by
  funext d; simp only [grad3, tri_smul1, tri_smul2, Pi.smul_apply, smul_eq_mul]; ring

/-- **Separation.** If a piece and its gradient vanish on the line `ℝX`, each homogeneous part does. -/
lemma separate (P : Piece3) (X : Fin 3 → ℝ)
    (hv : ∀ u : ℝ, val P (u • X) = 0) (hg : ∀ u : ℝ, grd P (u • X) = 0) :
    P.1 = 0 ∧ P.2.1 = 0 ∧ Q2 P.2.2.1 X = 0 ∧ P.2.2.1 *ᵥ X = 0 ∧
      K3 P.2.2.2 X = 0 ∧ grad3 P.2.2.2 X = 0 := by
  have v : ∀ u : ℝ, P.1 + u * (P.2.1 ⬝ᵥ X) + u ^ 2 * Q2 P.2.2.1 X + u ^ 3 * K3 P.2.2.2 X = 0 := by
    intro u; have := hv u
    rwa [val, dotProduct_smul, smul_eq_mul, Q2_smul, K3_smul] at this
  have g : ∀ u : ℝ, P.2.1 + (2 * u) • (P.2.2.1 *ᵥ X) + u ^ 2 • grad3 P.2.2.2 X = 0 := by
    intro u; have := hg u
    rwa [grd, mulVec_smul, grad3_smul, smul_smul] at this
  have v0 := v 0; have v1 := v 1; have v2 := v (-1); have v3 := v 2
  norm_num at v0 v1 v2 v3
  have g0 := g 0; have g1 := g 1; have g2 := g (-1)
  norm_num at g0
  have hL : P.2.1 = 0 := g0
  rw [hL] at g1 g2
  have hBX : P.2.2.1 *ᵥ X = 0 := by
    funext d
    have a := congrFun g1 d; have b := congrFun g2 d
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at a b
    simp only [Pi.zero_apply]; nlinarith
  have hG : grad3 P.2.2.2 X = 0 := by
    funext d
    have a := congrFun g1 d
    simp only [hBX, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at a
    simp only [Pi.zero_apply]; linarith
  refine ⟨by linarith, hL, by linarith, hBX, by linarith, hG⟩

/-! ## `S¹_{≤3}` -/

variable (c : Fin 3 → ℝ)

/-- The plane of interior face `e`, scaled by `u`. -/
lemma plane_smul (e : Fin 30) (s t u : ℝ) :
    u • (s • v c (ei e) + t • v c (ej e)) = (u * s) • v c (ei e) + (u * t) • v c (ej e) := by
  rw [smul_add, smul_smul, smul_smul]

lemma K3_zero (X : Fin 3 → ℝ) : K3 (0 : Fin 3 → Fin 3 → Fin 3 → ℝ) X = 0 := by simp [K3, tri]
lemma grad3_zero (X : Fin 3 → ℝ) : grad3 (0 : Fin 3 → Fin 3 → Fin 3 → ℝ) X = 0 := by
  funext d; simp [grad3, tri]

lemma grad3_tadd (T T' : Fin 3 → Fin 3 → Fin 3 → ℝ) (X : Fin 3 → ℝ) :
    grad3 (T + T') X = grad3 T X + grad3 T' X := by
  funext d; simp only [grad3, tri_tadd, Pi.add_apply]; ring
lemma grad3_tsub (T T' : Fin 3 → Fin 3 → Fin 3 → ℝ) (X : Fin 3 → ℝ) :
    grad3 (T - T') X = grad3 T X - grad3 T' X := by
  funext d; simp only [grad3, tri_tsub, Pi.sub_apply]; ring
lemma grad3_tsmul (r : ℝ) (T : Fin 3 → Fin 3 → Fin 3 → ℝ) (X : Fin 3 → ℝ) :
    grad3 (r • T) X = r • grad3 T X := by
  funext d; simp only [grad3, tri_tsmul, Pi.smul_apply, smul_eq_mul]; ring

lemma val_add (P P' : Piece3) (X : Fin 3 → ℝ) : val (P + P') X = val P X + val P' X := by
  simp only [val, Prod.fst_add, Prod.snd_add, add_dotProduct, Q2, add_mulVec, dotProduct_add, K3,
    tri_tadd]; ring
lemma val_sub (P P' : Piece3) (X : Fin 3 → ℝ) : val (P - P') X = val P X - val P' X := by
  simp only [val, Prod.fst_sub, Prod.snd_sub, sub_dotProduct, Q2, sub_mulVec, dotProduct_sub, K3,
    tri_tsub]; ring
lemma val_smul (r : ℝ) (P : Piece3) (X : Fin 3 → ℝ) : val (r • P) X = r * val P X := by
  simp only [val, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, Q2, smul_mulVec, dotProduct_smul,
    K3, tri_tsmul, smul_eq_mul]; ring
lemma grd_add (P P' : Piece3) (X : Fin 3 → ℝ) : grd (P + P') X = grd P X + grd P' X := by
  simp only [grd, Prod.snd_add, Prod.fst_add, add_mulVec, smul_add, grad3_tadd]; abel
lemma grd_sub (P P' : Piece3) (X : Fin 3 → ℝ) : grd (P - P') X = grd P X - grd P' X := by
  simp only [grd, Prod.snd_sub, Prod.fst_sub, sub_mulVec, smul_sub, grad3_tsub]; abel
lemma grd_smul (r : ℝ) (P : Piece3) (X : Fin 3 → ℝ) : grd (r • P) X = r • grd P X := by
  simp only [grd, Prod.smul_snd, Prod.smul_fst, smul_mulVec, grad3_tsmul, smul_add]
  rw [smul_comm (2 : ℝ) r]

/-- `C¹` splines of degree `≤ 3` on `Δ_c`. -/
def S1le3 : Submodule ℝ (Fin 20 → Piece3) where
  carrier := {P | (∀ f, (P f).2.2.1ᵀ = (P f).2.2.1 ∧ Sym3 (P f).2.2.2) ∧ ∀ e : Fin 30, ∀ s t : ℝ,
    val (P (FK e)) (s • v c (ei e) + t • v c (ej e)) = val (P (FL e)) (s • v c (ei e) + t • v c (ej e)) ∧
    grd (P (FK e)) (s • v c (ei e) + t • v c (ej e)) = grd (P (FL e)) (s • v c (ei e) + t • v c (ej e))}
  add_mem' := by
    rintro P P' ⟨h1, h2⟩ ⟨g1, g2⟩
    refine ⟨fun f => ⟨?_, ?_⟩, fun e s t => ⟨?_, ?_⟩⟩
    · simp [transpose_add, (h1 f).1, (g1 f).1]
    · intro a b d
      simp only [Pi.add_apply, Prod.snd_add]
      exact ⟨by rw [((h1 f).2 a b d).1, ((g1 f).2 a b d).1], by rw [((h1 f).2 a b d).2, ((g1 f).2 a b d).2]⟩
    · rw [Pi.add_apply, Pi.add_apply, val_add, val_add, (h2 e s t).1, (g2 e s t).1]
    · rw [Pi.add_apply, Pi.add_apply, grd_add, grd_add, (h2 e s t).2, (g2 e s t).2]
  zero_mem' := ⟨fun f => ⟨by simp, fun a b d => by simp⟩, fun e s t => ⟨rfl, rfl⟩⟩
  smul_mem' := by
    rintro r P ⟨h1, h2⟩
    refine ⟨fun f => ⟨?_, ?_⟩, fun e s t => ⟨?_, ?_⟩⟩
    · simp [transpose_smul, (h1 f).1]
    · intro a b d
      simp only [Pi.smul_apply, Prod.smul_snd, smul_eq_mul]
      exact ⟨by rw [((h1 f).2 a b d).1], by rw [((h1 f).2 a b d).2]⟩
    · rw [Pi.smul_apply, Pi.smul_apply, val_smul, val_smul, (h2 e s t).1]
    · rw [Pi.smul_apply, Pi.smul_apply, grd_smul, grd_smul, (h2 e s t).2]

/-- The difference of the two pieces across interior face `e`. -/
def dif (P : Fin 20 → Piece3) (e : Fin 30) : Piece3 := P (FK e) - P (FL e)

/-- **Decomposition**: the homogeneous parts of a spline are `C¹` separately. -/
lemma decompose {P : Fin 20 → Piece3} (hP : P ∈ S1le3 c) (e : Fin 30) :
    (P (FK e)).1 = (P (FL e)).1 ∧ (P (FK e)).2.1 = (P (FL e)).2.1 ∧
    ∀ s t : ℝ, let X := s • v c (ei e) + t • v c (ej e)
      Q2 ((P (FK e)).2.2.1 - (P (FL e)).2.2.1) X = 0 ∧ ((P (FK e)).2.2.1 - (P (FL e)).2.2.1) *ᵥ X = 0 ∧
      K3 ((P (FK e)).2.2.2 - (P (FL e)).2.2.2) X = 0 ∧
      grad3 ((P (FK e)).2.2.2 - (P (FL e)).2.2.2) X = 0 := by
  have sep : ∀ s t : ℝ, _ := fun s t => separate (dif P e) (s • v c (ei e) + t • v c (ej e))
    (fun u => by
      rw [dif, val_sub, plane_smul, sub_eq_zero]; exact (hP.2 e (u * s) (u * t)).1)
    (fun u => by
      rw [dif, grd_sub, plane_smul, sub_eq_zero]; exact (hP.2 e (u * s) (u * t)).2)
  obtain ⟨ha, hL, -⟩ := sep 0 0
  refine ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hL, fun s t => ?_⟩
  obtain ⟨-, -, hQ, hB, hK, hG⟩ := sep s t
  exact ⟨hQ, hB, hK, hG⟩

/-- Spline ↦ (global constant, global linear part, quadratic part, cubic part). -/
noncomputable def split3 : S1le3 c →ₗ[ℝ] ℝ × (Fin 3 → ℝ) × Spl2 c × Spl3 c where
  toFun P := ((P.1 0).1, (P.1 0).2.1,
    ⟨fun f => (P.1 f).2.2.1, fun f => (P.2.1 f).1, fun e s t =>
      ⟨((decompose c P.2 e).2.2 s t).1, ((decompose c P.2 e).2.2 s t).2.1⟩⟩,
    ⟨fun f => (P.1 f).2.2.2, fun f => (P.2.1 f).2, fun e s t =>
      ⟨((decompose c P.2 e).2.2 s t).2.2.1, ((decompose c P.2 e).2.2 s t).2.2.2⟩⟩)
  map_add' P P' := by ext <;> simp
  map_smul' r P := by ext <;> simp

theorem split3_bijective : Function.Bijective (split3 c) := by
  constructor
  · intro P P' h
    have ha : (P.1 0).1 = (P'.1 0).1 := congrArg (fun x => x.1) h
    have hL : (P.1 0).2.1 = (P'.1 0).2.1 := congrArg (fun x => x.2.1) h
    have hB : ∀ f, (P.1 f).2.2.1 = (P'.1 f).2.2.1 := fun f => congrArg (fun x => x.2.2.1.1 f) h
    have hT : ∀ f, (P.1 f).2.2.2 = (P'.1 f).2.2.2 := fun f => congrArg (fun x => x.2.2.2.1 f) h
    have hca : ∀ f, (P.1 f).1 = (P'.1 f).1 := fun f => by
      rw [all_eq (fun f => (P.1 f).1) (fun e => (decompose c P.2 e).1) f,
        all_eq (fun f => (P'.1 f).1) (fun e => (decompose c P'.2 e).1) f, ha]
    have hcL : ∀ f, (P.1 f).2.1 = (P'.1 f).2.1 := fun f => by
      rw [all_eq (fun f => (P.1 f).2.1) (fun e => (decompose c P.2 e).2.1) f,
        all_eq (fun f => (P'.1 f).2.1) (fun e => (decompose c P'.2 e).2.1) f, hL]
    apply Subtype.ext
    funext f
    exact Prod.ext (hca f) (Prod.ext (hcL f) (Prod.ext (hB f) (hT f)))
  · rintro ⟨a, L, B, T⟩
    refine ⟨⟨fun f => (a, L, B.1 f, T.1 f), fun f => ⟨B.2.1 f, T.2.1 f⟩, fun e s t => ?_⟩, ?_⟩
    · obtain ⟨q1, q2⟩ := B.2.2 e s t
      obtain ⟨k1, k2⟩ := T.2.2 e s t
      refine ⟨?_, ?_⟩
      · rw [← sub_eq_zero, ← val_sub]
        simp only [val, Prod.mk_sub_mk, sub_self, zero_dotProduct, zero_add, q1, k1]
      · rw [← sub_eq_zero, ← grd_sub]
        simp only [grd, Prod.mk_sub_mk, sub_self, q2, k2, smul_zero, add_zero]
    · simp [split3]

/-- **`dim S¹₃(Δ_c) = 39`** for every interior centre: 1 + 3 + 9 + 26. -/
theorem finrank_S1le3 (hc : c ∈ interior (convexHull ℝ (Set.range p))) :
    finrank ℝ (S1le3 c) = 39 := by
  rw [(LinearEquiv.ofBijective _ (split3_bijective c)).finrank_eq, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_prod, finrank_Spl2 c hc, finrank_Spl3 c hc]
  simp

/-! ## `S¹_{≤2}` -/

abbrev Piece2 := ℝ × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ

/-- A degree `≤ 2` piece as a `Piece3` with zero cubic part. -/
def up (P : Piece2) : Piece3 := (P.1, P.2.1, P.2.2, 0)

lemma up_add (P P' : Piece2) : up (P + P') = up P + up P' := by
  simp [up]
lemma up_smul (r : ℝ) (P : Piece2) : up (r • P) = r • up P := by
  simp [up]
lemma up_sub (P P' : Piece2) : up (P - P') = up P - up P' := by
  simp [up]

/-- `C¹` splines of degree `≤ 2` on `Δ_c` (same value and gradient conditions). -/
def S1le2 : Submodule ℝ (Fin 20 → Piece2) where
  carrier := {P | (∀ f, (P f).2.2ᵀ = (P f).2.2) ∧ ∀ e : Fin 30, ∀ s t : ℝ,
    val (up (P (FK e))) (s • v c (ei e) + t • v c (ej e)) =
      val (up (P (FL e))) (s • v c (ei e) + t • v c (ej e)) ∧
    grd (up (P (FK e))) (s • v c (ei e) + t • v c (ej e)) =
      grd (up (P (FL e))) (s • v c (ei e) + t • v c (ej e))}
  add_mem' := by
    rintro P P' ⟨h1, h2⟩ ⟨g1, g2⟩
    refine ⟨fun f => by simp [transpose_add, h1 f, g1 f], fun e s t => ⟨?_, ?_⟩⟩
    · rw [Pi.add_apply, Pi.add_apply, up_add, up_add, val_add, val_add, (h2 e s t).1, (g2 e s t).1]
    · rw [Pi.add_apply, Pi.add_apply, up_add, up_add, grd_add, grd_add, (h2 e s t).2, (g2 e s t).2]
  zero_mem' := ⟨fun f => by simp, fun e s t => ⟨rfl, rfl⟩⟩
  smul_mem' := by
    rintro r P ⟨h1, h2⟩
    refine ⟨fun f => by simp [transpose_smul, h1 f], fun e s t => ⟨?_, ?_⟩⟩
    · rw [Pi.smul_apply, Pi.smul_apply, up_smul, up_smul, val_smul, val_smul, (h2 e s t).1]
    · rw [Pi.smul_apply, Pi.smul_apply, up_smul, up_smul, grd_smul, grd_smul, (h2 e s t).2]

lemma decompose2 {P : Fin 20 → Piece2} (hP : P ∈ S1le2 c) (e : Fin 30) :
    (P (FK e)).1 = (P (FL e)).1 ∧ (P (FK e)).2.1 = (P (FL e)).2.1 ∧
    ∀ s t : ℝ, let X := s • v c (ei e) + t • v c (ej e)
      Q2 ((P (FK e)).2.2 - (P (FL e)).2.2) X = 0 ∧ ((P (FK e)).2.2 - (P (FL e)).2.2) *ᵥ X = 0 := by
  have sep : ∀ s t : ℝ, _ := fun s t =>
    separate (up (P (FK e)) - up (P (FL e))) (s • v c (ei e) + t • v c (ej e))
    (fun u => by rw [val_sub, plane_smul, sub_eq_zero]; exact (hP.2 e (u * s) (u * t)).1)
    (fun u => by rw [grd_sub, plane_smul, sub_eq_zero]; exact (hP.2 e (u * s) (u * t)).2)
  obtain ⟨ha, hL, -⟩ := sep 0 0
  refine ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hL, fun s t => ?_⟩
  obtain ⟨-, -, hQ, hB, -, -⟩ := sep s t
  exact ⟨hQ, hB⟩

noncomputable def split2 : S1le2 c →ₗ[ℝ] ℝ × (Fin 3 → ℝ) × Spl2 c where
  toFun P := ((P.1 0).1, (P.1 0).2.1,
    ⟨fun f => (P.1 f).2.2, fun f => P.2.1 f, fun e s t =>
      ⟨((decompose2 c P.2 e).2.2 s t).1, ((decompose2 c P.2 e).2.2 s t).2⟩⟩)
  map_add' P P' := by ext <;> simp
  map_smul' r P := by ext <;> simp

theorem split2_bijective : Function.Bijective (split2 c) := by
  constructor
  · intro P P' h
    have ha : (P.1 0).1 = (P'.1 0).1 := congrArg (fun x => x.1) h
    have hL : (P.1 0).2.1 = (P'.1 0).2.1 := congrArg (fun x => x.2.1) h
    have hB : ∀ f, (P.1 f).2.2 = (P'.1 f).2.2 := fun f => congrArg (fun x => x.2.2.1 f) h
    have hca : ∀ f, (P.1 f).1 = (P'.1 f).1 := fun f => by
      rw [all_eq (fun f => (P.1 f).1) (fun e => (decompose2 c P.2 e).1) f,
        all_eq (fun f => (P'.1 f).1) (fun e => (decompose2 c P'.2 e).1) f, ha]
    have hcL : ∀ f, (P.1 f).2.1 = (P'.1 f).2.1 := fun f => by
      rw [all_eq (fun f => (P.1 f).2.1) (fun e => (decompose2 c P.2 e).2.1) f,
        all_eq (fun f => (P'.1 f).2.1) (fun e => (decompose2 c P'.2 e).2.1) f, hL]
    apply Subtype.ext
    funext f
    exact Prod.ext (hca f) (Prod.ext (hcL f) (hB f))
  · rintro ⟨a, L, B⟩
    refine ⟨⟨fun f => (a, L, B.1 f), fun f => B.2.1 f, fun e s t => ?_⟩, ?_⟩
    · obtain ⟨q1, q2⟩ := B.2.2 e s t
      refine ⟨?_, ?_⟩
      · rw [← sub_eq_zero, ← val_sub]
        simp only [up, val, Prod.mk_sub_mk, sub_self, zero_dotProduct, q1, K3_zero, add_zero]
      · rw [← sub_eq_zero, ← grd_sub]
        simp only [up, grd, Prod.mk_sub_mk, sub_self, q2, grad3_zero, smul_zero, add_zero]
    · simp [split2]

/-- **`dim S¹₂(Δ_c) = 13`** for every interior centre: 1 + 3 + 9. -/
theorem finrank_S1le2 (hc : c ∈ interior (convexHull ℝ (Set.range p))) :
    finrank ℝ (S1le2 c) = 13 := by
  rw [(LinearEquiv.ofBijective _ (split2_bijective c)).finrank_eq, Module.finrank_prod,
    Module.finrank_prod, finrank_Spl2 c hc]
  simp

/-- info: 'IcoTotal.finrank_S1le2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finrank_S1le2

/-- info: 'IcoTotal.finrank_S1le3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finrank_S1le3

end IcoTotal
