import Mathlib

/-!
# The regular icosahedron, shared definitions

Vertices, edges and faces of the icosahedron with vertices the cyclic shifts of `(0, ±1, ±φ)`,
in the order of the all-centres supplement (`../supplement/Icosahedral-star.md`). Coordinates
live in `ℤ[φ]`, encoded as integer pairs, so that combinatorial facts are decided by evaluation;
`ev` sends them to any commutative ring with a chosen `φ`, and over `ℝ` the lemmas `ev_eq_zero`
(irrationality of `φ`) and `edges_spec` tie the encoding to the real geometry.

Used by `IcoFixed27.lean` (fixed determinant) and `IcoExceptional.lean` (exceptional set).
-/

open Matrix

namespace Ico

/-! ## The icosahedron over `ℤ[φ]` -/

/-- An element `a + b φ` of `ℤ[φ]`, as the pair `(a, b)`. -/
abbrev Zφ := ℤ × ℤ

/-- Product in `ℤ[φ]`, using `φ² = φ + 1`. -/
def mulZ (x y : Zφ) : Zφ := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def addZ (x y : Zφ) : Zφ := (x.1 + y.1, x.2 + y.2)

/-- Coordinate `a` of vertex `i`. Vertex `3m + k` is `(0, s, tφ)` rotated left `k` times,
with `(s, t)` the `m`-th of `(-1,-1), (-1,1), (1,-1), (1,1)` (the supplement's order). -/
def PZ (i : Fin 12) (a : Fin 3) : Zφ :=
  let m := i.val / 3
  let k := i.val % 3
  let s : ℤ := if m < 2 then -1 else 1
  let t : ℤ := if m % 2 = 0 then -1 else 1
  match (a.val + k) % 3 with
  | 0 => (0, 0)
  | 1 => (s, 0)
  | _ => (0, t)

def dotZ (i j : Fin 12) : Zφ :=
  addZ (addZ (mulZ (PZ i 0) (PZ j 0)) (mulZ (PZ i 1) (PZ j 1))) (mulZ (PZ i 2) (PZ j 2))

/-- All pairs `i < j`, lexicographically. -/
def pairs : List (Fin 12 × Fin 12) :=
  (List.finRange 12).flatMap fun i => ((List.finRange 12).filter (i < ·)).map fun j => (i, j)

/-- The edges: pairs with `p_i · p_j = φ`. -/
def edges : List (Fin 12 × Fin 12) := pairs.filter fun e => dotZ e.1 e.2 == (0, 1)

def isEdge (i j : Fin 12) : Bool := edges.contains (i, j)

/-- The faces: triples `i < j < k` that are pairwise edges, lexicographically. -/
def faces : List (Fin 12 × Fin 12 × Fin 12) :=
  edges.flatMap fun e =>
    ((List.finRange 12).filter fun k => e.2 < k && isEdge e.1 k && isEdge e.2 k).map
      fun k => (e.1, e.2, k)

def inF (F : Fin 12 × Fin 12 × Fin 12) (i : Fin 12) : Bool :=
  i == F.1 || i == F.2.1 || i == F.2.2

/-- Columns of `M_F`: the edges not inside `F`. -/
def colsF (F : Fin 12 × Fin 12 × Fin 12) : List (Fin 12 × Fin 12) :=
  edges.filter fun e => !(inF F e.1 && inF F e.2)

/-- Row vertices of `M_F`: the vertices not in `F`. -/
def rowsF (F : Fin 12 × Fin 12 × Fin 12) : List (Fin 12) :=
  (List.finRange 12).filter fun i => !inF F i

theorem shape :
    edges.length = 30 ∧ faces.length = 20 ∧
    ∀ F ∈ faces, (rowsF F).length = 9 ∧ (colsF F).length = 27 := by
  decide +kernel

/-! ## The matrix over an arbitrary commutative ring -/

section Ring

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `a + b φ` in `R`. -/
def ev (φ : R) (x : Zφ) : R := (x.1 : R) + (x.2 : R) * φ

/-- The coordinates of vertex `i` in `R`. -/
def P (φ : R) (i : Fin 12) (a : Fin 3) : R := ev φ (PZ i a)

lemma ev_map (f : R →+* S) (φ : R) (x : Zφ) : f (ev φ x) = ev (f φ) x := by
  simp [ev]

lemma ev_mulZ {φ : R} (hφ : φ ^ 2 = φ + 1) (x y : Zφ) :
    ev φ (mulZ x y) = ev φ x * ev φ y := by
  simp only [ev, mulZ]; push_cast; linear_combination (-(↑x.2 * ↑y.2) : R) * hφ

lemma ev_addZ (φ : R) (x y : Zφ) : ev φ (addZ x y) = ev φ x + ev φ y := by
  simp only [ev, addZ]; push_cast; ring

end Ring

/-! ## Over `ℝ` -/


open scoped goldenRatio

/-- `a + b φ = 0` in `ℝ` only for `a = b = 0`. -/
lemma ev_eq_zero {a b : ℤ} (h : (a : ℝ) + (b : ℝ) * φ = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp at h; exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hφ : φ = -(a : ℝ) / b := by rw [eq_div_iff hb']; linarith
    exact Real.goldenRatio_irrational.ne_rat ((-a : ℚ) / b) (by rw [hφ]; push_cast; ring)

/-- The real vertices: `edges` is exactly the set of pairs with `p_i · p_j = φ`. -/
theorem edges_spec (i j : Fin 12) (hij : i < j) :
    (i, j) ∈ edges ↔ ∑ a, P φ i a * P φ j a = φ := by
  have hsum : ∑ a, P φ i a * P φ j a = ev φ (dotZ i j) := by
    simp only [dotZ, ev_addZ, ev_mulZ Real.goldenRatio_sq, P, Fin.sum_univ_three]
  have hpair : (i, j) ∈ pairs := by
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    exact ⟨i, j, hij, rfl⟩
  rw [hsum]
  simp only [edges, List.mem_filter, hpair, true_and, beq_iff_eq]
  constructor
  · intro h; rw [h]; simp [ev]
  · intro h
    have h0 : ((dotZ i j).1 : ℝ) + (((dotZ i j).2 - 1 : ℤ) : ℝ) * φ = 0 := by
      simp only [ev] at h; push_cast; linarith
    obtain ⟨h1, h2⟩ := ev_eq_zero h0
    exact Prod.ext h1 (by omega)

/-- The face list, in lexicographic order. -/
theorem faces_eq : faces = [((0 : Fin 12), (1 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (1 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (2 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (5 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (5 : Fin 12), (7 : Fin 12)), ((1 : Fin 12), (2 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (3 : Fin 12), (7 : Fin 12)), ((1 : Fin 12), (3 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (4 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (4 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (7 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (8 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (9 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (6 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (8 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (9 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (6 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (7 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (10 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (10 : Fin 12), (11 : Fin 12))] := by
  decide +kernel

end Ico
