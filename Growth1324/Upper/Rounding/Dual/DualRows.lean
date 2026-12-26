import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Finite real rows, with the first index of a matrix always its output. -/
noncomputable section
namespace Folded
open Finset

abbrev Vec (J : Type) := J → ℝ
abbrev Mat (I J : Type) := I → Vec J

variable {I J D : Type} [Fintype J] [Fintype D] [Fintype I]

def dot (x y : Vec J) : ℝ := ∑ j, x j * y j
def mv (A : Mat I J) (x : Vec J) : Vec I := fun i => dot (A i) x
def tr (A : Mat I J) : Mat J I := fun j i => A i j
def mm (A : Mat I J) (B : Mat J D) : Mat I D := fun i d => dot (A i) (tr B d)
def energy (x : Vec J) : ℝ := ∑ j, (x j)^2
def length (x : Vec J) : ℝ := √(energy x)

theorem adjoint (A : Mat I J) (x : Vec J) (u : Vec I) :
    dot (mv (tr A) u) x = dot u (mv A x) := by
  simp only [mv, tr, dot, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [Fintype I] in
theorem compose (A : Mat I J) (B : Mat J D) (x : Vec D) :
    mv (mm A B) x = mv A (mv B x) := by
  funext i
  simp only [mv, mm, tr, dot, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem dot_sub (x y z : Vec J) :
    dot (fun j => x j - y j) z = dot x z - dot y z := by
  simp only [dot, sub_mul, sum_sub_distrib]

theorem cs (x y : Vec J) : dot x y ≤ length x * length y := by
  exact Real.sum_mul_le_sqrt_mul_sqrt univ x y

/-- The transpose of the tail matrix inverts the forward difference. -/
structure Difference (J : Type) [Fintype J] where
  delta : Vec J → Vec J
  back : Mat J J
  undo : ∀ x, mv (tr back) (delta x) = x

theorem cancel (d : Difference J) (z x : Vec J) :
    dot (mv d.back z) (d.delta x) = dot z x := by
  have flip (a b : Vec J) : dot a b = dot b a := by simp only [dot, mul_comm]
  rw [flip, ← adjoint, d.undo, flip]

structure Guard (σ η : Vec J) : Prop where
  positive : ∀ j, 0 < σ j
  dualPositive : ∀ j, 0 < η j
  reciprocal : ∀ j, 1 ≤ σ j * η j

def gaugeSq (d : Difference J) (H : Mat D J) (σ x : Vec J) : ℝ :=
  energy (mv H x) + ∑ j, (σ j * d.delta x j)^2

def gauge (d : Difference J) (H : Mat D J) (σ x : Vec J) : ℝ :=
  √(gaugeSq d H σ x)

def pair (a : Vec D) (b : Vec J) : Vec (D ⊕ J) := Sum.elim a b

variable (d : Difference J) (H : Mat D J) (σ η : Vec J)

def dual (ρ : Vec J) (u : Vec D) : Vec (D ⊕ J) :=
  pair u (fun j => η j * mv d.back (fun k => ρ k - mv (tr H) u k) j)

theorem split_dot (ρ x : Vec J) (u : Vec D) :
    dot ρ x = dot u (mv H x) +
      dot (mv d.back (fun k => ρ k - mv (tr H) u k)) (d.delta x) := by
  rw [cancel, dot_sub, adjoint, add_sub_cancel]

theorem weighted (h : Guard σ η) (ρ x : Vec J) (u : Vec D) :
    dot ρ x ≤ gauge d H σ x * length (dual d H η ρ u) := by
  let v := pair (mv H x) (fun j => (η j)⁻¹ * d.delta x j)
  have small : energy v ≤ gaugeSq d H σ x := by
    unfold energy gaugeSq
    rw [Fintype.sum_sum_type]
    refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
    change ((η j)⁻¹ * d.delta x j)^2 ≤ _
    rw [mul_pow, mul_pow]
    have e := (inv_le_iff_one_le_mul₀ (h.dualPositive j)).mpr (h.reciprocal j)
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (inv_pos.mpr (h.dualPositive j)).le (h.positive j).le).mpr e) (sq_nonneg _)
  have eq : dot ρ x = dot (dual d H η ρ u) v := by
    rw [split_dot d H ρ x u]
    unfold dot
    rw [Fintype.sum_sum_type]
    refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
    simp only [v, pair, dual, Sum.elim_inr]
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (h.dualPositive j).ne', one_mul]
  rw [eq, mul_comm]
  exact (cs _ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt small)
    (Real.sqrt_nonneg _))

variable [DecidableEq J]

def eye : Mat J J := fun j k => if j = k then 1 else 0

theorem eye_mv (x : Vec J) : mv eye x = x := by
  funext j
  simp [mv, eye, dot, ite_mul]

def free : Difference J where
  delta := id
  back := eye
  undo x := by
    funext j
    simp [mv, tr, eye, dot, ite_mul]

/-- No idempotence or minimization requirement on Z. -/
def W (Z : Mat D J) : Mat (D ⊕ J) J :=
  Sum.elim Z (fun j k => η j *
    mm d.back (fun a b => eye a b - mm (tr H) Z a b) j k)

theorem W_apply (Z : Mat D J) (ρ : Vec J) :
    mv (W d H η Z) ρ = dual d H η ρ (mv Z ρ) := by
  have sub : mv (fun a b => eye a b - mm (tr H) Z a b) ρ =
      fun a => ρ a - mv (tr H) (mv Z ρ) a := by
    funext a
    rw [← compose]
    change dot _ ρ = _
    rw [dot_sub (eye a) (mm (tr H) Z a)]
    exact congrArg (· - _) (congrFun (eye_mv ρ) a)
  funext i
  cases i with
  | inl i => rfl
  | inr j =>
    simp only [W, mv, dot, dual, pair, Sum.elim_inr, mul_assoc, ← mul_sum]
    change η j * mv (mm d.back (fun a b => eye a b - mm (tr H) Z a b)) ρ j = _
    rw [compose, sub]
    rfl

theorem dual_bound (Z : Mat D J) (h : Guard σ η) (ρ x : Vec J) :
    dot ρ x ≤ gauge d H σ x * length (mv (W d H η Z) ρ) := by
  rw [W_apply]
  exact weighted d H σ η h ρ x _

end Folded
