import Tests.Paper.PairBound
import Tests.Paper.StationaryMean

/-! # The mean of a mark in the window, for the words of the units

Section 4.6, (37), for the law of the page. -/

namespace PaperLower
open Domino Domino.Motif
open Domino.Reverse (Words)
open Finset
noncomputable section

/-- The value of 𝔣 at the position n, counted from 0, in the marks of the units of a list, one unit after the other. The
unit o has `len o` marks, and `f o j` is the value of 𝔣 at its mark number j. If there is no mark at the position n, the
value is 0. -/
def valueAt {α : Type} (len : α → ℕ) (f : α → ℕ → ℝ) : List α → ℕ → ℝ
  | [], _ => 0
  | o :: l, n => if n < len o then f o n else valueAt len f l (n - len o)

variable {a b : ℕ}

/-- 𝔼_∞ 𝔣 = (1/𝒩̄) 𝔼 ∑ 𝔣, the stationary mean. The sum runs over the marks of one unit. The function 𝔣 may depend on the
unit, its words and the number of the mark, so also on the forest and the gap of the draw. -/
def stationaryMean (s : Forest → ℕ → ℝ) (f : UnitWords a b → ℕ → ℝ) : ℝ :=
  (∑ o, unitProb s o * ∑ j ∈ range (unitCount o), f o j) / meanCount s a b

/-- 𝔼 𝔣(mark at the position n) for m independent units with J blanks in front of their marks. It counts 0 if there is
no mark at this position. -/
def positionMean (s : Forest → ℕ → ℝ) (m : ℕ) (f : UnitWords a b → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ v : Fin m → UnitWords a b, (∏ l, unitProb s (v l)) * ∑ J ∈ range (a+b),
    blankLaw s a b J * (if n < J then 0 else valueAt unitCount f (List.ofFn v) (n - J))

/-- Var 𝒩, the variance of the number of marks of one unit. -/
def countVariance (s : Forest → ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ o : UnitWords a b, unitProb s o * ((unitCount o : ℝ) - meanCount s a b)^2

section
variable {α : Type} [Fintype α] (w : Words α) (f : α → ℕ → ℝ)

/-- The recursion of the library is the mean over m independent units. -/
private theorem obs_eq (m n : ℕ) :
    w.obs f m n = ∑ v : Fin m → α, independentLaw w v * valueAt w.len f (List.ofFn v) n := by
  induction m generalizing n with
  | zero =>
    simp only [List.ofFn_zero,valueAt,mul_zero,sum_const_zero]
    rfl
  | succ m ih =>
    rw [Domino.Transport.Batch.cons_sum]
    change ∑ o, w.p o * (if n < w.len o then f o n else w.obs f m (n - w.len o)) = _
    refine sum_congr rfl fun o _ ↦ ?_
    have law (v : Fin m → α) :
        independentLaw w (Fin.cons o v : Fin (m+1) → α) = w.p o * independentLaw w v := by
      simp only [independentLaw,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    have units (v : Fin m → α) : List.ofFn (Fin.cons o v : Fin (m+1) → α) = o :: List.ofFn v := by
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
    simp only [law,units,valueAt,mul_assoc]
    rw [← mul_sum]
    refine congrArg (w.p o * ·) ?_
    by_cases h : n < w.len o
    · simp only [h,↓reduceIte]
      rw [← sum_mul,independentLaw_sum,one_mul]
    · simp only [h,↓reduceIte]
      exact ih _

private theorem padded_eq (m n : ℕ) (hn : w.cap ≤ n) :
    ∑ v : Fin m → α, independentLaw w v * ∑ J ∈ range w.cap,
      w.delay J * (if n < J then 0 else valueAt w.len f (List.ofFn v) (n - J)) = w.padded f m n := by
  rw [Words.padded]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun J hJ ↦ ?_
  have no : ¬ n < J := not_lt.mpr ((mem_range.mp hJ).le.trans hn)
  rw [obs_eq,mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [ite_eq_right no]
  exact mul_left_comm _ _ _

end

/-- (37), (eq:stationarymean), for the law of the page. Let M be a bound for |𝔣| and w = m^{2/3}. At every position
k₀+i of the window, 0 ≤ i < k, where k₀ = a+b and k = `windowSize s a b m`, the mean of 𝔣 differs from the stationary
mean by at most M · m Var 𝒩 / w², and this is M Var 𝒩 · m^{-1/3}. If the window is empty, there is no such i. -/
theorem eq_stationarymean_units {s : Forest → ℕ → ℝ} (hs : Sites s) (ne : (a,b) ≠ (0,0))
    (f : UnitWords a b → ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ o j, j < unitCount o → |f o j| ≤ M)
    {m i : ℕ} (hm : 0 < m) (hi : i < windowSize s a b m) :
    |positionMean s m f (a+b+i) - stationaryMean s f| ≤
        M * (m * countVariance s a b / ((m:ℝ)^(2/3:ℝ))^2) ∧
      M * (m * countVariance s a b / ((m:ℝ)^(2/3:ℝ))^2) = M * countVariance s a b * (m:ℝ)^(-(1/3):ℝ) := by
  have some : 0 < windowSize s a b m := (Nat.zero_le i).trans_lt hi
  rw [windowSize] at some
  have large := Nat.pos_of_floor_pos some
  have window := (windowSize_spec s a b m (by linarith only [large]) (windowSize s a b m)).mpr le_rfl
  have mean : positionMean s m f (a+b+i) = (unitWords s hs ne).padded f m (a+b+i) :=
    padded_eq (unitWords s hs ne) f m (a+b+i) (Nat.le_add_right _ _)
  rw [mean]
  exact eq_stationarymean (unitWords s hs ne) f hM hf hm window hi

/-- info: 'PaperLower.eq_stationarymean_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_stationarymean_units

end
end PaperLower
