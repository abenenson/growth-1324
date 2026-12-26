module

public import Growth1324.Lower.Finite.Prices.Chart.Tails.Statements
public import Mathlib.Algebra.BigOperators.Intervals

/-! # The telescope over tails, and equal tails of a row

`early_step` compares column `j` with its tail. An inner cut that is not a turn has the same two columns as
in the tail, so its convolution is the old one. At a turn the total of the left column splits into the
total of its own tail and the rise. `pair_short` sums the increments under one repeated total.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Checker.Direct.Chart.Whole
open Finset

/-! ## Two sums of natural numbers -/

/-- A sum over a list without repetitions inside `1, …, n`, as a sum over the range. -/
theorem sum_listed {l : List ℕ} {n : ℕ} (f : ℕ → ℕ) (once : l.Nodup)
    (inner : ∀ v ∈ l, 1 ≤ v ∧ v < n+1) :
    (l.map f).sum = ∑ v ∈ range n, if v+1 ∈ l then f (v+1) else 0 := by
  have none : 0 ∉ l := fun z ↦ absurd (inner 0 z).1 (by decide)
  have e : l.toFinset = (range (n+1)).filter (· ∈ l) := by
    ext v
    rw [List.mem_toFinset,mem_filter,mem_range]
    exact ⟨fun h ↦ ⟨(inner v h).2,h⟩,fun h ↦ h.2⟩
  rw [← List.sum_toFinset f once,e,sum_filter,sum_range_succ',ite_eq_right none,add_zero]

/-- A convolution whose second factor is constant from `a` to `m`. -/
theorem sum_flat {m a : ℕ} (le : a ≤ m) (x s : ℕ → ℕ)
    (flat : ∀ k, a ≤ k → k ≤ m → s k = s a) :
    ∑ k ∈ range (m+1), x k * s (m-k) =
      (∑ k ∈ range a, x (m-k) * s k) + (∑ k ∈ range (m-a+1), x k) * s a := by
  have low : ∑ k ∈ range (m-a+1), x k * s (m-k) = (∑ k ∈ range (m-a+1), x k) * s a := by
    rw [sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have lt := mem_range.mp hk
    rw [flat (m-k) (by omega) (Nat.sub_le _ _)]
  have high : ∑ k ∈ range a, x (m-a+1+k) * s (m-(m-a+1+k)) = ∑ k ∈ range a, x (m-k) * s k := by
    rw [← sum_range_reflect (fun k ↦ x (m-k) * s k) a]
    refine sum_congr rfl fun k hk ↦ ?_
    have lt := mem_range.mp hk
    have old : m-(m-a+1+k) = a-1-k := by omega
    have new : m-(a-1-k) = m-a+1+k := by omega
    simp only [old,new]
  have size : m+1 = m-a+1+a := by omega
  rw [size,sum_range_add,low,high]
  exact Nat.add_comm _ _

/-! ## The telescope over the tails of the columns -/

section
variable {g : Grid} {q : Plan} {p : Box → ℕ} {i j r l : ℕ}

/-- A convolution splits when the left column loses its first letter. -/
theorem pair_rise
    (grow : ∀ k ≤ (g.row i).key.length, suf g p i k ((g.col l).x 1) ≤ suf g p i k l) :
    pair g p i r l = pair g p i r ((g.col l).x 1) + change g p i r l := by
  rw [pair,pair,change,← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [rise,← Nat.mul_add,Nat.add_sub_of_le (grow _ (Nat.sub_le _ _))]

theorem early_zero : EarlyZero := by
  intro g q p i j fits hj len
  have start := (fits.start j hj).1
  have stop := (fits.stop j hj).1
  rw [len] at stop
  refine ⟨start.symm.trans stop,?_⟩
  rw [early,len,sum_range_zero]

/-- An inner cut of a column against the cut of the tail one place earlier. -/
theorem cut_turn (hp : p = Box.lo ∨ p = Box.hi) (fits : q.Fits g) (loaded : Loaded g q i)
    (hj : j < g.breadth) {v : ℕ} (lt : v+1 < (g.col j).key.length) :
    pair g p i ((g.col j).x (v+1)) ((g.col j).y (v+1)) =
      pair g p i ((g.col (q.tail j)).x v) ((g.col (q.tail j)).y v) +
        if v+1 ∈ q.turns j then change g p i ((g.col j).x (v+1)) ((g.col j).y (v+1)) else 0 := by
  have x := fits.right j hj (v+1) (Nat.le_add_left 1 v) lt
  rw [Nat.add_sub_cancel] at x
  by_cases turn : v+1 ∈ q.turns j
  · have y := fits.turn j hj (v+1) turn
    rw [Nat.add_sub_cancel] at y
    rw [ite_eq_left turn,← x,← y]
    exact pair_rise (loaded.grow p hp j hj (v+1) turn)
  · have y := fits.same j hj (v+1) (Nat.le_add_left 1 v) lt turn
    rw [Nat.add_sub_cancel] at y
    rw [ite_eq_right turn,add_zero,x,y]

theorem early_step : EarlyStep := by
  intro g q p i j hp fits loaded hj pos
  have len := (fits.tail j hj pos).2
  have turns : ((q.turns j).map fun v ↦ change g p i ((g.col j).x v) ((g.col j).y v)).sum =
      ∑ v ∈ range (g.col (q.tail j)).key.length, if v+1 ∈ q.turns j then
        change g p i ((g.col j).x (v+1)) ((g.col j).y (v+1)) else 0 :=
    sum_listed (fun v ↦ change g p i ((g.col j).x v) ((g.col j).y v)) (fits.distinct j hj)
      (by rw [len]; exact fits.inner j hj)
  have first : early g p i j = (∑ v ∈ range (g.col (q.tail j)).key.length,
      pair g p i ((g.col j).x (v+1)) ((g.col j).y (v+1))) + pair g p i j 0 := by
    rw [early,← len,sum_range_succ',(fits.start j hj).1,(fits.start j hj).2]
  have inner : ∑ v ∈ range (g.col (q.tail j)).key.length,
      pair g p i ((g.col j).x (v+1)) ((g.col j).y (v+1)) =
      ∑ v ∈ range (g.col (q.tail j)).key.length,
        (pair g p i ((g.col (q.tail j)).x v) ((g.col (q.tail j)).y v) +
          if v+1 ∈ q.turns j then change g p i ((g.col j).x (v+1)) ((g.col j).y (v+1)) else 0) := by
    refine sum_congr rfl fun v hv ↦ ?_
    have lt := mem_range.mp hv
    exact cut_turn hp fits loaded hj (by omega)
  rw [turns,first,inner,sum_add_distrib,early]
  exact Nat.add_right_comm _ _ _

/-! ## The sum of the increments -/

/-- Row zero repeats its total as its increment. -/
theorem last_zero (g : Grid) (r : ℕ) : (g.get 0 r).last = (g.get 0 r).total := rfl

/-- The increments of the prefixes up to `n` add to the total of prefix `n`. -/
theorem sum_inc (fits : RowFits g i)
    (climb : ∀ k < (g.row i).key.length, pre g p i k r + inc g p i (k+1) r = pre g p i (k+1) r)
    {n : ℕ} (le : n ≤ (g.row i).key.length) :
    ∑ k ∈ range (n+1), inc g p i k r = pre g p i n r := by
  induction n with
  | zero => rw [sum_range_succ,sum_range_zero,zero_add,inc,pre,fits.start.1,last_zero]
  | succ n ih => rw [sum_range_succ,ih (by omega),climb n (by omega)]

theorem pair_short : PairShort := by
  intro g q p i r l hp fits loaded hr _
  have total : ∑ k ∈ range ((g.row i).key.length-letter g i+1), inc g p i k r =
      pre g p i ((g.row i).key.length-letter g i) r :=
    sum_inc fits (fun k hk ↦ loaded.climb p hp k hk r hr) (Nat.sub_le _ _)
  have flat : ∀ k, letter g i ≤ k → k ≤ (g.row i).key.length →
      suf g p i k l = suf g p i (letter g i) l := by
    intro k low high
    rw [suf,suf,fits.flat k low high]
  have e := sum_flat fits.last_le (fun k ↦ inc g p i k r) (fun k ↦ suf g p i k l) flat
  rw [pair,← total]
  exact e

end

end Domino.Checker.Direct.Chart.Whole
