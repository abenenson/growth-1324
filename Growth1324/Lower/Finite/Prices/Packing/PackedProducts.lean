module

public import Growth1324.Lower.Finite.Prices.Cuts.CutTest
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring

/-! # Packing nonnegative dot products into natural numbers

Separate consecutive rows by twice the row length. Multiplying by a
single reversed vector places every row's dot product at a known digit.
A sufficient radix can be computed just from sums of input entries.
-/
@[expose] public section
namespace Domino.Checker.Packed
open Finset

variable {ι κ : Type} {B : ℕ}

/-- Repeated exponents are allowed. The size condition excludes carries
from all lower positions at once. -/
theorem digit_sum (s : Finset ι) (v p : ι → ℕ) (k : ℕ) (cap : ∑ i ∈ s, v i < B) :
    digit B k (∑ i ∈ s, v i * B^p i) = ∑ i ∈ s, if p i = k then v i else 0 := by
  have hb : 0 < B := Nat.zero_lt_of_lt cap
  let lo (i : ι) := if p i < k then v i * B^p i else 0
  let mid (i : ι) := if p i = k then v i else 0
  let hi (i : ι) := if k < p i then v i * B^(p i - (k+1)) else 0
  have split (i : ι) : v i * B^p i = lo i + (mid i + hi i * B) * B^k := by
    rcases lt_trichotomy (p i) k with h|h|h
    · simp [lo,mid,hi,h,h.ne,h.not_gt]
    · simp [lo,mid,hi,h]
    · simp only [lo,mid,hi,ite_eq_left h,ite_eq_right h.not_gt,ite_eq_right h.ne',
        zero_add]
      rw [mul_assoc (v i) _ B, ← pow_succ, mul_assoc, ← pow_add, show p i - (k+1) + 1 + k = p i by omega]
  have low : ∑ i ∈ s, lo i < B^k := by
    cases k with
    | zero => simp [lo]
    | succ k =>
      rw [pow_succ']
      refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right cap (pow_pos hb k))
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      dsimp [lo]
      split
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega))
      exact Nat.zero_le _
  have center : ∑ i ∈ s, mid i < B := by
    refine lt_of_le_of_lt (sum_le_sum fun i _ ↦ ?_) cap
    unfold mid
    split <;> omega
  simp only [digit, split, sum_add_distrib, ← sum_mul]
  rw [Nat.add_mul_div_right _ _ (pow_pos hb k), Nat.div_eq_of_lt low,
    zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt center]

/-- One natural multiplication computes an arbitrary grouped collection
of nonnegative pair products. -/
theorem digit_product (s : Finset ι) (t : Finset κ) (x p : ι → ℕ) (y q : κ → ℕ)
    (k : ℕ) (cap : (∑ i ∈ s, x i) * (∑ j ∈ t, y j) < B) :
    digit B k ((∑ i ∈ s, x i * B^p i) * (∑ j ∈ t, y j * B^q j)) =
      ∑ i ∈ s, ∑ j ∈ t, if p i + q j = k then x i * y j else 0 := by
  have h : ∑ a ∈ s ×ˢ t, x a.1 * y a.2 < B := by
    simpa only [sum_product, ← mul_sum, ← sum_mul] using cap
  have e := digit_sum _ _ (fun a ↦ p a.1 + q a.2) k h
  rw [sum_product, sum_product] at e
  refine Eq.trans (congrArg (digit B k) ?_) e
  rw [sum_mul]
  simp only [mul_sum, pow_add]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

def rows (B m n : ℕ) (a : ℕ → ℕ → ℕ) :=
  ∑ u ∈ range m ×ˢ range n, a u.1 u.2 * B^(2*n*u.1 + u.2)

def reverse (B n : ℕ) (b : ℕ → ℕ) :=
  ∑ j ∈ range n, b j * B^(n-j)

/-- Extract one row of a matrix-vector product from the same integer
product for all rows. -/
theorem matvec {m n r : ℕ} (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ) (hr : r < m)
    (cap : (∑ i ∈ range m, ∑ j ∈ range n, a i j) * (∑ j ∈ range n, b j) < B) :
    digit B (2*n*r+n) (rows B m n a * reverse B n b) =
      ∑ j ∈ range n, a r j * b j := by
  have h : (∑ u ∈ range m ×ˢ range n, a u.1 u.2) * (∑ j ∈ range n, b j) < B := by
    rwa [sum_product]
  rw [rows, reverse, digit_product _ _ _ (fun u ↦ 2*n*u.1 + u.2) _ (fun j ↦ n-j) _ h,
    sum_product, sum_eq_single_of_mem r (mem_range.mpr hr)]
  · dsimp only
    apply sum_congr rfl
    intro j hj
    rw [sum_eq_single_of_mem j hj]
    · rw [ite_eq_left (by have := mem_range.mp hj; omega)]
    intro l hl ne
    rw [ite_eq_right (by have := mem_range.mp hl; omega)]
  intro i _ ne
  dsimp only
  apply sum_eq_zero
  intro j hj
  apply sum_eq_zero
  intro l hl
  have hj' := mem_range.mp hj
  have hl' := mem_range.mp hl
  apply ite_eq_right
  rcases lt_or_gt_of_ne ne with h|h
  · have le := Nat.mul_le_mul_left (2*n) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at le
    omega
  have le := Nat.mul_le_mul_left (2*n) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at le
  omega

def columns (B m n l : ℕ) (b : ℕ → ℕ → ℕ) :=
  ∑ u ∈ range l ×ˢ range n, b u.2 u.1 * B^(2*n*(m*u.1) + (n-u.2))

private theorem separate {i j m s t : ℕ} (hi : i < m) (hj : j < m)
    (e : i + m*s = j + m*t) : i = j ∧ s = t := by
  have h := congrArg (· / m) e
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hi),
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hi),
    Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj,zero_add,zero_add] at h
  exact ⟨by rw [h] at e; exact Nat.add_right_cancel e,h⟩

/-- One product supplies a whole rectangular tile. The columns have
stride m times the row stride, so every output uses a different digit
whenever the shared dimension is nonzero. -/
theorem matmul {m n l r c : ℕ} (a b : ℕ → ℕ → ℕ) (hr : r < m) (hc : c < l)
    (cap : (∑ i ∈ range m, ∑ j ∈ range n, a i j) *
      (∑ s ∈ range l, ∑ t ∈ range n, b t s) < B) :
    digit B (2*n*(r+m*c)+n) (rows B m n a * columns B m n l b) =
      ∑ j ∈ range n, a r j * b j c := by
  have h : (∑ u ∈ range m ×ˢ range n, a u.1 u.2) *
      (∑ u ∈ range l ×ˢ range n, b u.2 u.1) < B := by
    rwa [sum_product, sum_product]
  have key (i j s t : ℕ) (hi : i < m) (hj : j < n) (ht : t < n)
      (e : 2*n*i+j + (2*n*(m*s)+(n-t)) = 2*n*(r+m*c)+n) :
      i = r ∧ s = c ∧ t = j := by
    have e' : j+(n-t) + (2*n)*(i+m*s) = n + (2*n)*(r+m*c) := by
      rw [mul_add (2*n) i]; omega
    obtain ⟨eq₁,eq₂⟩ := separate (by omega) (by omega) e'
    obtain ⟨ir,sc⟩ := separate hi hr eq₂
    exact ⟨ir,sc,by omega⟩
  rw [rows,columns,digit_product _ _ _ (fun u ↦ 2*n*u.1 + u.2)
    _ (fun u ↦ 2*n*(m*u.1)+(n-u.2)) _ h]
  simp only [sum_product]
  rw [sum_eq_single_of_mem r (mem_range.mpr hr)]
  · apply sum_congr rfl
    intro j hj
    rw [sum_eq_single_of_mem c (mem_range.mpr hc)]
    · rw [sum_eq_single_of_mem j hj]
      · have := mem_range.mp hj
        rw [ite_eq_left (by rw [mul_add (2*n) r]; omega)]
      intro t ht ne
      exact ite_eq_right (fun e ↦ ne (key _ _ _ _ hr (mem_range.mp hj) (mem_range.mp ht) e).2.2)
    intro s _ ne
    exact sum_eq_zero fun _ ht ↦ ite_eq_right
      (fun e ↦ ne (key _ _ _ _ hr (mem_range.mp hj) (mem_range.mp ht) e).2.1)
  intro i hi ne
  exact sum_eq_zero fun _ hj ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ ht ↦
    ite_eq_right (fun e ↦ ne
      (key _ _ _ _ (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp ht) e).1)

end Domino.Checker.Packed
