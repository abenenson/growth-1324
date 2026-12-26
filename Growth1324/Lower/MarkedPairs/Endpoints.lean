module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Endpoint differences and unpaid jumps

At an endpoint receiving no new gain the entire desired mass arrives from
earlier endpoints. Propagate the barycentre of their two scores. Convexity
then permits a single score per endpoint, even with holes in the paid set.
-/
@[expose] public section
namespace Domino.Endpoint
noncomputable section
open Finset

/-- Move a difference across every paired jump. The rightmost cumulative
sum is essential. This is an identity in any noncommutative ring. -/
theorem move {R : Type} [Ring R] (M D U : R) (h : U * D = 1) (cs : List R) :
    cs.foldr (fun c x ↦ M * c * x) (M * U) =
      M * U * cs.foldr (fun c x ↦ D * c * (M * U) * x) 1 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldr_cons, ih, ← mul_assoc, mul_assoc M U D, h, mul_one]

/-- Returning to the original coordinates combines the two jump tables. -/
theorem renewal {R : Type} [Ring R] (A B D U X P T : R)
    (h : U * D = 1) (hx : D * (1-A) * X = 1)
    (hp : (1-D*B*X) * P = 1) (ht : T * (1-A-B) = 1) :
    X * P = T * U := by
  have hi : D * (1-A-B) * (X*P) = 1 := by
    rw [mul_sub, ← mul_assoc, sub_mul, hx, hp]
  calc
    _ = T * U * (D * (1-A-B)) * (X*P) := by
      rw [← mul_assoc (T*U) D, mul_assoc T U D, h, mul_one, ht, one_mul]
    _ = _ := by rw [mul_assoc, hi, mul_one]

private theorem tangent (x y : ℝ) :
    (1 + x - y) * Real.exp y ≤ Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
  rw [← Real.exp_add, sub_add_cancel, show x-y+1 = 1+x-y by ring] at h
  exact h

/-- A path ends at a paid jump or inherits all its mass from earlier gaps.
At an unpaid endpoint only first moments of the two coordinates are needed. -/
structure Rows where
  paid : ℕ → Prop
  mass : ℕ → ℝ
  x : ℕ → ℝ
  y : ℕ → ℝ
  step : ℕ → ℕ → ℝ
  mass_nn : ∀ i, 0 ≤ mass i
  step_nn : ∀ i j, 0 ≤ step i j
  flow : ∀ i, ¬ paid i → mass i = ∑ j ∈ range i, step i j * mass j
  first : ∀ i, ¬ paid i → mass i * x i = ∑ j ∈ range i, step i j * mass j * x j
  second : ∀ i, ¬ paid i → mass i * y i = ∑ j ∈ range i, step i j * mass j * y j

/-- The lower score kernel on a pair of transformed rows. -/
def score (a b : Rows) (i j : ℕ) :=
  a.mass i * b.mass j * Real.exp (a.x i * b.x j + a.y i * b.y j)

theorem score_swap (a b : Rows) (i j : ℕ) : score a b i j = score b a j i := by
  unfold score
  rw [mul_comm (a.mass i), mul_comm (a.x i), mul_comm (a.y i)]

theorem score_flow (a b : Rows) (i j : ℕ) (hi : ¬ a.paid i) :
    score a b i j ≤ ∑ k ∈ range i, a.step i k * score a b k j := by
  let z (k : ℕ) := a.x k * b.x j + a.y k * b.y j
  let w (k : ℕ) := a.step i k * a.mass k
  have e : (∑ k ∈ range i, w k * (1 + z k - z i)) = a.mass i := by
    simp only [z, w, mul_sub, mul_add, mul_one, sum_sub_distrib, sum_add_distrib,
      ← mul_assoc, ← sum_mul, ← a.flow i hi, ← a.first i hi, ← a.second i hi]
    ring
  calc
    _ = (∑ k ∈ range i, w k * (1 + z k - z i)) * b.mass j * Real.exp (z i) := by
      rw [e]; rfl
    _ ≤ _ := by
      rw [sum_mul, sum_mul]
      apply sum_le_sum
      intro k _
      have h := mul_le_mul_of_nonneg_left (tangent (z k) (z i))
        (mul_nonneg (mul_nonneg (a.step_nn i k) (a.mass_nn k)) (b.mass_nn j))
      unfold score
      dsimp [w,z] at *
      linarith only [h]

/-- If `K` dominates its two one-step sums, checking pairs of paid endpoints suffices. Each
unpaid score is bounded by a weighted sum of scores at earlier endpoints. -/
theorem propagate (a b : Rows) (K : ℕ → ℕ → ℝ)
    (left : ∀ i j, (∑ k ∈ range i, a.step i k * K k j) ≤ K i j)
    (right : ∀ i j, (∑ k ∈ range j, b.step j k * K i k) ≤ K i j)
    (check : ∀ i j, a.paid i → b.paid j → score a b i j ≤ K i j)
    (i j : ℕ) : score a b i j ≤ K i j := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    by_cases hi : a.paid i
    · induction j using Nat.strong_induction_on with
      | ind j jh =>
        by_cases hj : b.paid j
        · exact check i j hi hj
        rw [score_swap]
        refine (score_flow b a j i hj).trans (le_trans ?_ (right i j))
        apply sum_le_sum
        intro k hk
        rw [score_swap]
        exact mul_le_mul_of_nonneg_left (jh k (mem_range.mp hk)) (b.step_nn j k)
    refine (score_flow a b i j hi).trans (le_trans ?_ (left i j))
    exact sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_left (ih k (mem_range.mp hk) j) (a.step_nn i k)

end
end Domino.Endpoint
