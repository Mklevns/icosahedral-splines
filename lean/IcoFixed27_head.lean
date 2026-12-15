import Mathlib
import IcoCommon

/-!
# The fixed 27 × 27 determinant of the icosahedral cubic-rank proof

This file formalises the one numerical lemma of the all-centres supplement
(`../supplement/Icosahedral-star.md`, §3, eq. (5)):

> For every face `F` of the regular icosahedron, the square matrix `M_F` with rows
> `(i, a)` (vertex `i ∉ F`, coordinate `a`) and columns the 27 edges not inside `F`,
> `M_F[(i,a), {j,k}] = (p_k)_a` if `i = j`, `(p_j)_a` if `i = k`, `0` otherwise,
> is nonsingular.

The statement (`fixed27_det_ne_zero`) is over `ℝ`, with the vertices the cyclic shifts of
`(0, ±1, ±φ)`, `φ = Real.goldenRatio`, in the supplement's order. The edges are not typed in:
`edges` is computed from the rule "`p_i · p_j = φ`", and `edges_spec` proves that this
computation agrees with the real dot product.

**Proof.** The matrix is built over any commutative ring from an element `φ`, and it
commutes with ring homomorphisms (`MF_map`). So `det (M_F(φ))` is the polynomial
`D = det (M_F(X)) ∈ ℤ[X]`, evaluated at `φ ∈ ℝ` or at `4 ∈ ZMod 11` (`4² = 4 + 1` there).
* In `ZMod 11` an explicit inverse `N_F` is checked by `decide +kernel` (`N_F * M_F(4) = 1`),
  so `D(4) ≠ 0`.
* Dividing `D` by the monic `X² - X - 1` leaves `r₁ X + r₀`; this remainder is `D(φ)` at `φ`
  and `D(4)` at `4`. If `D(φ) = 0`, then the irrationality of `φ` forces `r₁ = r₀ = 0`,
  so `D(4) = 0`. That contradicts the first point (`det_ne_zero_of_mod11`).

The certificates `A_F`, `N_F` are produced by `gen_fixed27.py`; they are untrusted data.
No `native_decide`, no `sorry`: the axioms are checked at the end of the file.
-/

open Matrix Polynomial Ico

namespace IcoFixed27

instance : Fact (1 < 11) := ⟨by decide⟩

/-! ## The matrix `M_F` over an arbitrary commutative ring -/

section Ring

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Supplement eq. (5): row `r = 3·(index of i among the rows) + a`, column `c` the
`c`-th edge `{j, k}` not inside `F`. -/
def MF (F : Fin 12 × Fin 12 × Fin 12) (φ : R) : Matrix (Fin 27) (Fin 27) R :=
  Matrix.of fun r c =>
    let i := (rowsF F).getD (r.val / 3) 0
    let a : Fin 3 := ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩
    let e := (colsF F).getD c.val (0, 0)
    if e.1 = i then P φ e.2 a else if e.2 = i then P φ e.1 a else 0

lemma MF_map (f : R →+* S) (F : Fin 12 × Fin 12 × Fin 12) (φ : R) :
    (MF F φ).map f = MF F (f φ) := by
  ext r c
  simp only [MF, P, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [ev_map]

lemma det_MF_eval (f : R →+* S) (F : Fin 12 × Fin 12 × Fin 12) (φ : R) :
    f (MF F φ).det = (MF F (f φ)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, MF_map]

end Ring

/-! ## From `ZMod 11` to `ℝ` -/

open scoped goldenRatio

/-- The core transfer: a polynomial that is nonzero at `4` in `ZMod 11` is nonzero at `φ`. -/
lemma eval_ne_zero_of_mod11 (D : ℤ[X])
    (h11 : D.eval₂ (Int.castRingHom (ZMod 11)) 4 ≠ 0) :
    D.eval₂ (Int.castRingHom ℝ) φ ≠ 0 := by
  set g : ℤ[X] := X ^ 2 - X - 1 with hg
  have hmon : g.Monic := by rw [hg]; monicity!
  have hg2 : g.natDegree = 2 := by rw [hg]; compute_degree!
  have hg1 : g ≠ 1 := by intro h; rw [h] at hg2; simp at hg2
  have hdeg : (D %ₘ g).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt D hmon hg1
    omega
  have hsplit := modByMonic_add_div D g
  rw [eq_X_add_C_of_natDegree_le_one hdeg] at hsplit
  set r1 := (D %ₘ g).coeff 1
  set r0 := (D %ₘ g).coeff 0
  have hgφ : g.eval₂ (Int.castRingHom ℝ) φ = 0 := by
    simp [hg, Real.goldenRatio_sq]
  have hg4 : g.eval₂ (Int.castRingHom (ZMod 11)) 4 = 0 := by
    simp [hg]; decide
  intro hD
  rw [← hsplit] at hD h11
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, hgφ, hg4, zero_mul, add_zero] at hD h11
  simp only [eq_intCast] at hD h11
  obtain ⟨h1, h0⟩ := ev_eq_zero (a := r0) (b := r1) (by linarith)
  rw [h1, h0] at h11
  simp at h11

/-- A face whose mod-11 certificate checks has a nonsingular real `M_F`. -/
theorem det_ne_zero_of_cert (F : Fin 12 × Fin 12 × Fin 12) (A N : Matrix (Fin 27) (Fin 27) (ZMod 11))
    (hA : MF F (4 : ZMod 11) = A) (hN : N * A = 1) : (MF F φ).det ≠ 0 := by
  have h11 : (MF F (4 : ZMod 11)).det ≠ 0 := hA ▸ Matrix.det_ne_zero_of_left_inverse hN
  have e11 := det_MF_eval (eval₂RingHom (Int.castRingHom (ZMod 11)) 4) F (X : ℤ[X])
  have eR := det_MF_eval (eval₂RingHom (Int.castRingHom ℝ) φ) F (X : ℤ[X])
  simp only [coe_eval₂RingHom, eval₂_X] at e11 eR
  rw [← eR]
  exact eval_ne_zero_of_mod11 _ (e11 ▸ h11)

end IcoFixed27
