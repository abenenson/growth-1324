module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Predictor for a marked renewal with signed bills

At one grid site, M includes the discounted mark budget. Subtract its
ordinary continuations before adding a new increment. Neither this bill
nor a paid mark's improvement over its predecessors needs to be positive.

`Driver.equation` computes the right side of the renewal by a gap update.
`Driver.predict` bounds it by a forward pass through a suffix with independently
rounded rate ceilings and residual floors.
-/
@[expose] public section
namespace Domino.Predictor
open Finset
noncomputable section

/-- Ordinary steps, discounted marked intervals, ordinary initial runs, and rates. -/
structure Driver where
  Q : ℕ → ℕ → ℝ
  M : ℕ → ℕ → ℝ
  strict : ∀ i j, j ≤ i → M i j = 0
  R : ℕ → ℝ
  initial : R 0 = 1
  runs : ∀ n, R (n+1) = ∑ i ∈ range (n+1), R i * Q i (n+1)
  r : ℕ → ℝ
  positive : ∀ i, 0 < r i

namespace Driver
variable (d : Driver)

/-- Trial product. Index 0 of the rate array is immaterial. -/
def Z : ℕ → ℝ
  | 0 => 1
  | i+1 => Z i * d.r (i+1)

/-- Right side of the marked renewal at a gap. -/
def W (n : ℕ) := 2 * d.R n + ∑ i ∈ range n, d.Z i * d.M i n

/-- Signed bill, including the empty mark at length one. -/
def bill (i n : ℕ) := d.M i n - ∑ k ∈ range n, d.M i k * d.Q k n

/-- Residual, relative to the trial product. -/
def h (i : ℕ) := d.W i / d.Z i - 1

/-- Combine before dropping any terms. -/
def combined (i n : ℕ) := d.Q i n + d.bill i n

theorem Z_pos (i : ℕ) : 0 < d.Z i := by
  induction i with
  | zero => exact zero_lt_one
  | succ i ih => exact mul_pos ih (d.positive _)

theorem initial_h : d.h 0 = 1 := by
  norm_num [h,W,Z,d.initial]

/-- The ordinary part of a discounted mass cancels against the preceding W terms. -/
theorem equation (n : ℕ) :
    d.W (n+1) = ∑ i ∈ range (n+1), d.Z i * (d.combined i (n+1) + d.Q i (n+1) * d.h i) := by
  let N := n+1
  have extend (k : ℕ) (hk : k < N) :
      d.W k = 2*d.R k + ∑ i ∈ range N, d.Z i * d.M i k := by
    rw [W]
    refine congrArg (_ + ·) (sum_subset (range_mono hk.le) fun i _ hi ↦ ?_)
    rw [d.strict i k (by simp only [mem_range] at hi; omega),mul_zero]
  have cross :
      (∑ k ∈ range N, (∑ i ∈ range N, d.Z i * d.M i k) * d.Q k N) =
      ∑ i ∈ range N, d.Z i * (∑ k ∈ range N, d.M i k * d.Q k N) := by
    simp only [sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have atGap (i : ℕ) (hi : i ∈ range N) :
      d.Z i * (d.combined i N + d.Q i N * d.h i) =
      2 * (d.R i * d.Q i N) +
      (∑ k ∈ range N, d.Z k * d.M k i) * d.Q i N +
      (d.Z i * d.M i N - d.Z i * (∑ k ∈ range N, d.M i k * d.Q k N)) := by
    rw [combined,bill,h,extend i (mem_range.mp hi)]
    have := d.Z_pos i
    field_simp
    ring
  rw [sum_congr rfl atGap,sum_add_distrib,sum_add_distrib,sum_sub_distrib,
    cross,← mul_sum,W,d.runs]
  unfold N
  ring

/-- A lower bound on the renewal value in units of `Z i` gives a residual bound via the rate inequality. -/
theorem payment {i : ℕ} {Y H : ℝ}
    (hy : Y * d.Z i ≤ d.W (i+1)) (test : (1+H) * d.r (i+1) ≤ Y) :
    H ≤ d.h (i+1) := by
  rw [h,le_sub_iff_add_le,add_comm,le_div_iff₀ (d.Z_pos _),Z,mul_comm (d.Z _),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right test (d.Z_pos i).le).trans hy

/-- A rounded pass ending at n+1. Use zero lower bounds on skipped gaps, and
include the base charge and empty mark in the final increment. A step with
zero carry needs no rate ceiling. -/
structure Pass (n : ℕ) where
  upper : ℕ → ℝ
  lower : ℕ → ℝ
  step : ℕ → ℝ
  inc : ℕ → ℝ
  V : ℕ → ℝ
  start : V 0 = 0
  nn : ∀ i ≤ n, 0 ≤ V i
  rate : ∀ i ≤ n, V i = 0 ∨ d.r i ≤ upper i
  residual : ∀ i ≤ n, 0 ≤ lower i
  ordinary : ∀ i ≤ n, 0 ≤ step i ∧ step i ≤ d.Q i (n+1)
  charge : ∀ i ≤ n, 0 ≤ inc i ∧ inc i ≤ d.combined i (n+1)
  pass : ∀ i ≤ n, V (i+1) ≤ V i / upper i + inc i + step i * lower i

/-- Truncation and use of frozen ceilings in a predictor are conservative even
when a paid bill is negative. The final quantity is in units of Z n. -/
theorem predict {n : ℕ} (p : d.Pass n) (past : ∀ i ≤ n, p.lower i ≤ d.h i) :
    p.V (n+1) * d.Z n ≤ d.W (n+1) := by
  let term := fun i ↦ d.combined i (n+1) + d.Q i (n+1) * d.h i
  have step (i : ℕ) (hi : i ≤ n) : p.V (i+1) ≤ p.V i / d.r i + term i := by
    refine (p.pass i hi).trans ?_
    rw [add_assoc]
    refine add_le_add ?_ (add_le_add (p.charge i hi).2 ?_)
    · rcases p.rate i hi with hv|hr
      · simp [hv]
      exact div_le_div_of_nonneg_left (p.nn i hi) (d.positive i) hr
    · obtain ⟨lo,up⟩ := p.ordinary i hi
      exact mul_le_mul up (past i hi) (p.residual i hi) (lo.trans up)
  have acc (k : ℕ) (hk : k ≤ n+1) :
      p.V k * d.Z (k-1) ≤ ∑ i ∈ range k, d.Z i * term i := by
    induction k with
    | zero => simp [p.start]
    | succ i ih =>
      rw [Nat.add_sub_cancel,sum_range_succ]
      have eq : p.V i / d.r i * d.Z i = p.V i * d.Z (i-1) := by
        cases i with
        | zero => simp [p.start]
        | succ j =>
          rw [Nat.add_sub_cancel,Z,mul_comm (d.Z j),← mul_assoc,
            div_mul_cancel₀ _ (d.positive _).ne']
      refine (mul_le_mul_of_nonneg_right (step i (by omega)) (d.Z_pos i).le).trans ?_
      rw [add_mul,eq,mul_comm (term i)]
      exact add_le_add (ih (by omega)) le_rfl
  rw [d.equation]
  exact acc (n+1) le_rfl

/-- A simultaneous induction over the true gaps. Each endpoint may use its own
pass, with rate ceilings and residual bounds that vary by endpoint. -/
theorem renewal (N : ℕ) (p : ∀ n, n < N → d.Pass n) (H : ℕ → ℝ)
    (hn : ∀ i ≤ N, 0 ≤ H i) (h0 : H 0 ≤ 1)
    (previous : ∀ n (hn : n < N), ∀ i ≤ n, (p n hn).lower i ≤ H i)
    (test : ∀ n (hn : n < N), (1+H (n+1)) * d.r (n+1) ≤ (p n hn).V (n+1)) :
    ∀ i ≤ N, H i ≤ d.h i ∧ d.Z i ≤ d.W i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have good : H i ≤ d.h i := by
      cases i with
      | zero => rwa [initial_h]
      | succ n =>
        refine d.payment (d.predict (p n hi) ?_) (test n hi)
        exact fun j hj ↦ (previous n hi j hj).trans (ih j (by omega) (by omega)).1
    refine ⟨good,?_⟩
    have h := (hn i hi).trans good
    rw [Driver.h,sub_nonneg,le_div_iff₀ (d.Z_pos _),one_mul] at h
    exact h

/-- At an empty gap only the immediately preceding step contributes. -/
theorem empty_update {i : ℕ} {a b L H : ℝ}
    (skip : ∀ k < i, d.Q k (i+1) = 0 ∧ d.bill k (i+1) = 0)
    (ha : a ≤ d.combined i (i+1)) (hb : 0 ≤ b) (hq : b ≤ d.Q i (i+1))
    (hL : 0 ≤ L) (prev : L ≤ d.h i) (test : (1+H)*d.r (i+1) ≤ a+b*L) :
    H ≤ d.h (i+1) := by
  refine d.payment ?_ test
  rw [d.equation,sum_range_succ,sum_eq_zero,zero_add,mul_comm]
  · exact mul_le_mul_of_nonneg_left
      (add_le_add ha (mul_le_mul hq prev hL (hb.trans hq))) (d.Z_pos i).le
  intro k hk
  obtain ⟨q,c⟩ := skip k (mem_range.mp hk)
  simp [combined,q,c]

/-- With the stated uniform bounds and constant rate, a nonnegative floor at or below the fixed point persists through empty runs,
including an initial run when the floor is at most one. -/
theorem tail {j n : ℕ} {a b E L : ℝ}
    (skip : ∀ i, j ≤ i → i < j+n → ∀ k < i, d.Q k (i+1) = 0 ∧ d.bill k (i+1) = 0)
    (bounds : ∀ i, j ≤ i → i < j+n →
      a ≤ d.combined i (i+1) ∧ b ≤ d.Q i (i+1) ∧ d.r (i+1) = E)
    (hb : 0 ≤ b) (he : b < E) (hL : 0 ≤ L) (fixed : L ≤ (a-E)/(E-b))
    (prev : L ≤ d.h j) : L ≤ d.h (j+n) := by
  rw [le_div_iff₀ (sub_pos.mpr he)] at fixed
  induction n with
  | zero => exact prev
  | succ n ih =>
    obtain ⟨ha,hq,hr⟩ := bounds (j+n) (by omega) (by omega)
    refine d.empty_update (i := j+n) (skip (j+n) (by omega) (by omega)) ha hb hq hL
      (ih (fun i h _ ↦ skip i h (by omega)) (fun i h _ ↦ bounds i h (by omega))) ?_
    rw [hr]
    linarith only [fixed]

/-- The signed difference computed from M agrees with bills propagated
through all ordinary paths. Here P omits the length-zero path. -/
theorem bill_eq (B P : ℕ → ℕ → ℝ) (i n : ℕ)
    (strict : ∀ k j, j ≤ k → P k j = 0)
    (paths : ∀ k < n, P k n = d.Q k n + ∑ j ∈ range n, P k j * d.Q j n)
    (factor : ∀ j ≤ n, d.M i j = B i j + ∑ k ∈ range j, B i k * P k j) :
    d.bill i n = B i n := by
  have mass (j : ℕ) (hj : j ∈ range n) :
      d.M i j = B i j + ∑ k ∈ range n, B i k * P k j := by
    rw [factor j (mem_range.mp hj).le]
    refine congrArg (_ + ·) (sum_subset (range_mono (mem_range.mp hj).le) fun k _ hk ↦ ?_)
    rw [strict k j (by simp only [mem_range] at hk; omega),mul_zero]
  rw [bill,factor n le_rfl]
  have cross : (∑ j ∈ range n, d.M i j * d.Q j n) = ∑ k ∈ range n, B i k * P k n := by
    refine Eq.trans (sum_congr rfl fun j hj ↦ congrArg (· * d.Q j n) (mass j hj)) ?_
    simp only [add_mul,sum_add_distrib,sum_mul,mul_assoc]
    rw [sum_comm (f := fun j k ↦ B i k * (P k j * d.Q j n)),← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [paths k (mem_range.mp hk),mul_add,mul_sum]
  rw [cross,add_sub_cancel_right]

end Driver
end
end Domino.Predictor
