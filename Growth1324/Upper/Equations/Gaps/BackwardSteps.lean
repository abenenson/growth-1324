module

public import Growth1324.Upper.Equations.Gaps.Errors
import Mathlib.Tactic.LinearCombination

/-! # From the rounded equations to the backward test

`passes_of_equations`: the equations of `StartEquations` and `GapEquations` give the backward test with seven gaps.

1. The stored first function is at least the true one plus `1/2`: `start_lower`. The allowance `2^34` covers the errors
   of survival.
2. The next stored function is at least the backward value of the stored one before, plus `1/2`: `step_lower`. The
   allowances `2^20` and `2^24` cover the errors of the descents.
3. The backward step at a site reads its argument only at the sites, and it keeps the order: `back_le_back`. So seven
   steps give the bound, and the test after the last gap compares it with `1/2`.

Of the function after the last gap only the test `GapEquations.last` is used: at most 0, for nonempty forests. -/

@[expose] public section
noncomputable section
open Domino Finset
open scoped Classical

namespace Growth1324.Upper.Gaps

variable {N : Entries} {K : Columns}

/-! ## The backward step reads only the sites -/

variable (R : Reader)

theorem token_congr {f g : Mask → ℝ} (h : ∀ i, Site i → f i = g i) : token R f = token R g :=
  eq_token R fun i => by rw [← h _ (site_down i)]; exact token_eq R f i

theorem gap_congr {f g : Mask → ℝ} (h : ∀ i, Site i → f i = g i) : ∀ i, Site i → gap R f i = gap R g i := by
  intro i hi
  rw [gap, gap, h i hi, token_congr R h]

theorem drop_congr (F : Domino.Forest) {f g : Mask → ℝ} (h : ∀ i, Site i → f i = g i) : drop R F f = drop R F g :=
  funext fun i => tsum_congr fun k => by rw [h _ (site_fall k i)]

theorem drops_congr (j : ℕ) {f g : Mask → ℝ} (h : ∀ i, Site i → f i = g i) :
    ∀ i, Site i → (drop R .nil)^[j] f i = (drop R .nil)^[j] g i := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro i _
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', drop_congr R .nil ih]

theorem back_congr {f g : Mask → ℝ} (h : ∀ i, Site i → f i = g i) : ∀ i, Site i → back R f i = back R g i := by
  intro i hi
  unfold back
  refine sup'_congr _ rfl fun j _ => ?_
  rw [gap_congr R h i hi, drops_congr R j (gap_congr R h) i hi]

/-- The backward step keeps the order of functions at the sites. -/
theorem back_le_back {f g : Mask → ℝ} (h : ∀ i, Site i → f i ≤ g i) : ∀ i, Site i → back R f i ≤ back R g i := by
  intro i hi
  rw [back_congr R (f := f) (g := fun i => if Site i then f i else 0) (fun i hi => (ite_eq_left hi).symm) i hi,
    back_congr R (f := g) (g := fun i => if Site i then g i else 0) (fun i hi => (ite_eq_left hi).symm) i hi]
  refine back_monotone R _ _ (fun i => ?_) i
  by_cases hi : Site i
  · simpa only [hi, ite_true] using h i hi
  · simp only [hi, ite_false, le_refl]

/-! ## Constants -/

theorem gap_const (c : ℝ) : gap R (fun _ => c) = fun _ => c := by
  have h : (fun _ : Mask => c) = token R fun _ => c := eq_token R fun i => by unfold Reader.α; ring
  funext i
  rw [gap, ← h]
  unfold Reader.α
  ring

theorem drop_scale (F : Domino.Forest) (c : ℝ) (f : Mask → ℝ) :
    drop R F (fun i => c * f i) = fun i => c * drop R F f i := by
  funext i
  simp only [drop]
  rw [← tsum_mul_left]
  exact tsum_congr fun g => by ring

theorem drops_scale (j : ℕ) (c : ℝ) (f : Mask → ℝ) :
    (drop R .nil)^[j] (fun i => c * f i) = fun i => c * (drop R .nil)^[j] f i := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply', ih, drop_scale]

/-! ## The first function -/

/-- The first function of the backward test. -/
def firstFunction (R : Reader) (F : Domino.Forest) (i : Mask) : ℝ :=
  child R F i - R.r (before 1 F) * child R (trim F) i

theorem size_trim (F : Domino.Forest) : size (trim F) ≤ size F := by
  induction F using trim.induct with
  | case1 => exact le_rfl
  | case2 => simp [trim, size]
  | case3 c f ih => simp only [trim, size] at ih ⊢; omega
  | case4 c d f ih => simp only [trim, size] at ih ⊢; omega

theorem start_lower (start : StartEquations N K) {F : Domino.Forest} (h : F ≠ .nil) (hF : size F ≤ 9) {i : Mask}
    (hi : Site i) : unit * (firstFunction N.reader F i + 1 / 2) ≤ K.start N F i := by
  have x := child_error start hF hi
  have y := child_error start ((size_trim F).trans hF) hi
  have r0 := (N.reader.r_pos (before 1 F)).le
  have r1 := N.reader.r_le (before 1 F)
  have round := div_table_bounds (N.r (before 1 F) * K.part 0 (trim F) i)
  have e : ((N.r (before 1 F) * K.part 0 (trim F) i : ℕ) : ℝ) / 2 ^ 26 =
      N.reader.r (before 1 F) * K.part 0 (trim F) i := by
    change _ = (N.r (before 1 F) : ℝ) / 2 ^ 26 * _
    rw [Nat.cast_mul]
    ring
  rw [e] at round
  rw [abs_le] at x y
  have a1 := mul_le_mul_of_nonneg_left y.1 r0
  rw [Columns.start, Nat.cast_sub (start.start_nonneg F i h hF hi), firstFunction]
  have half : unit * (1 / 2) = 2 ^ 59 := by norm_num [unit]
  push_cast
  linarith [round.2, x.2]

/-! ## The descents of one backward step -/

theorem row_mass (F : Domino.Forest) (i : Mask) {e : ℝ} (he : 0 ≤ e) : e * ∑' g, H R g F i ≤ e :=
  mul_le_of_le_one_right he (mass_le_one R F i)

/-- The gap values after `j` descents. -/
theorem power_error (start : StartEquations N K) (gaps : GapEquations N K) {n : ℕ} (hn : n ≤ 7) {F : Domino.Forest}
    (hF : size F ≤ 9) {Y : Mask → ℝ} (hY : ∀ i, Site i → |unit * Y i - K.Y n F i| ≤ 6) (j : ℕ) :
    ∀ i, Site i → |unit * (drop N.reader .nil)^[j] Y i - K.power n F j i| ≤ 6 + 600001 * j := by
  induction j with
  | zero => exact fun i hi => by simpa [Columns.power] using hY i hi
  | succ j ih =>
    intro i hi
    have small : ∀ i, Site i → (K.power n F j i : ℝ) ≤ 1 * unit := by
      intro i hi
      have h := power_le gaps.row_le (fun i hi => start.Y_le n F i hn hF hi) j i hi
      have : (K.power n F j i : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h
      rwa [one_mul]
    have x := descend_error start (I := .nil) (Nat.zero_le _) hi small ih
    have y := row_mass N.reader .nil i (show (0 : ℝ) ≤ 6 + 600001 * j by positivity)
    rw [Function.iterate_succ_apply']
    refine x.trans ?_
    simp only [size, pow_zero, mul_one]
    push_cast
    linarith

/-- The upper values for the probability of `j` descents. -/
theorem chance_error (start : StartEquations N K) (gaps : GapEquations N K) {j : ℕ} (hj : j ≤ 9) :
    ∀ i, Site i → |unit * (drop N.reader .nil)^[j] (fun _ => 1) i - K.chance j i| ≤ 1200002 * j := by
  induction j with
  | zero =>
    intro i _
    norm_num [unit, Columns.chance]
  | succ j ih =>
    intro i hi
    have ih := ih (by omega)
    have small : ∀ i, Site i → (K.chance j i : ℝ) ≤ 2 * unit := by
      intro i hi
      have h : K.chance j i ≤ 2 * 2 ^ 60 := (chance_le gaps.row_le j i hi).trans (by omega)
      have h : (K.chance j i : ℝ) ≤ 2 * 2 ^ 60 := by exact_mod_cast h
      exact h
    have x := descend_error start (I := .nil) (Nat.zero_le _) hi small ih
    have y := row_mass N.reader .nil i (show (0 : ℝ) ≤ 1200002 * j by positivity)
    have e : (K.chance (j + 1) i : ℝ) = ((K.descend .nil (K.chance j) i / 2 ^ 60 : ℕ) : ℝ) + 1 := by
      rw [Columns.chance, Nat.cast_add, Nat.cast_one]
    rw [Function.iterate_succ_apply', e]
    simp only [size, pow_zero, mul_one] at x
    rw [abs_le] at x ⊢
    push_cast
    constructor <;> linarith [x.1, x.2]

/-! ## One backward step -/

/-- A real number that is at most a sum with a subtraction that stops at zero. -/
theorem le_cast_sub (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (le_tsub_add : a ≤ a - b + b)

theorem half_le (a : ℕ) : (a : ℝ) / 2 - 1 ≤ ((a / 2 : ℕ) : ℝ) := by
  have h := (cast_div_bounds a (b := 2) (by norm_num)).1
  simpa using h

/-- The backward value of a stored function, minus its `1/2`, is at most the next stored function. -/
theorem step_lower (start : StartEquations N K) (gaps : GapEquations N K) {n : ℕ} (hn : n ≤ 7) {F : Domino.Forest}
    (hF : size F ≤ 9) {f : Mask → ℕ} (h : ∀ i, Site i → K.Y n F i = K.gapOf N n F (f i) i) {i : Mask} (hi : Site i) :
    unit * (back N.reader (fun i => f i / unit - 1 / 2) i + 1 / 2) ≤ K.next n F i := by
  have u0 := unit_pos
  let Y : Mask → ℝ := gap N.reader fun i => f i / unit
  have hY : ∀ i, Site i → |unit * Y i - K.Y n F i| ≤ 6 := by
    have := gap_error (N := N) (K := K) (n := n) (F := F) (f := f) (f' := fun i => f i / unit) (e := 0) h
      fun i _ => by rw [mul_div_cancel₀ _ u0.ne', sub_self, abs_zero]
    simpa only [zero_add] using this
  have shift : gap N.reader (fun i => f i / unit - 1 / 2) = Y - fun _ => 1 / 2 := by
    have := gap_sub N.reader (fun i => f i / unit) fun _ => 1 / 2
    rw [gap_const] at this
    exact this
  have cast : (K.next n F i : ℝ) = K.Y n F i + 2 ^ 24 +
      (((Icc 1 9).sup fun j => K.chance j i / 2 + 2 ^ 20 - K.power n F j i : ℕ) : ℝ) := by
    rw [Columns.next, Nat.cast_add, Nat.cast_add]
    norm_num
  have y := hY i hi
  rw [abs_le] at y
  suffices main : back N.reader (fun i => f i / unit - 1 / 2) i ≤ K.next n F i / unit - 1 / 2 by
    have := mul_le_mul_of_nonneg_left main u0.le
    rw [mul_sub, mul_div_cancel₀ _ u0.ne'] at this
    linarith
  refine sup'_le _ _ fun j hj => ?_
  rw [le_sub_iff_add_le, le_div_iff₀ u0, shift, cast]
  split_ifs with zero
  · have : (0 : ℝ) ≤ (((Icc 1 9).sup fun j => K.chance j i / 2 + 2 ^ 20 - K.power n F j i : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    simp only [Pi.sub_apply]
    linarith [y.1]
  · have hj9 : j ≤ 9 := by have := mem_range.1 hj; omega
    have top : K.chance j i / 2 + 2 ^ 20 - K.power n F j i ≤
        (Icc 1 9).sup fun j => K.chance j i / 2 + 2 ^ 20 - K.power n F j i :=
      le_sup (f := fun j => K.chance j i / 2 + 2 ^ 20 - K.power n F j i) (mem_Icc.2 ⟨by omega, hj9⟩)
    have top : ((K.chance j i / 2 + 2 ^ 20 - K.power n F j i : ℕ) : ℝ) ≤
        (((Icc 1 9).sup fun j => K.chance j i / 2 + 2 ^ 20 - K.power n F j i : ℕ) : ℝ) := by exact_mod_cast top
    have low := le_cast_sub (K.chance j i / 2 + 2 ^ 20) (K.power n F j i)
    have half := half_le (K.chance j i)
    rw [Nat.cast_add] at low
    have x := power_error start gaps hn hF hY j i hi
    have z := chance_error start gaps hj9 i hi
    rw [abs_le] at x z
    have scale := congrFun (drops_scale N.reader j (1 / 2) fun _ => 1) i
    simp only [mul_one] at scale
    have few : (j : ℝ) ≤ 9 := by exact_mod_cast hj9
    rw [drops_sub]
    simp only [Pi.sub_apply]
    rw [scale]
    push_cast at low
    linarith [y.1, x.1, z.2]

/-! ## Seven steps -/

end Growth1324.Upper.Gaps

namespace Growth1324.Upper
open Gaps

/-- The rounded equations give the backward test. -/
theorem passes_of_equations (N : Entries) (K : Columns) (start : StartEquations N K) (gaps : GapEquations N K) :
    Passes N.reader 7 := by
  intro F h hF
  have u0 := unit_pos
  -- the function before each gap, and its values
  have chain : ∀ n ≤ 6, ∃ f : Mask → ℕ, (∀ i, Site i → K.Y (n + 1) F i = K.gapOf N (n + 1) F (f i) i) ∧
      ∀ i, Site i → (back N.reader)^[n] (firstFunction N.reader F) i ≤ f i / unit - 1 / 2 := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨K.start N F, fun i hi => start.Y_one F i h hF hi, fun i hi => ?_⟩
      have := start_lower start h hF hi
      rw [le_sub_iff_add_le, le_div_iff₀ u0, mul_comm]
      exact this
    | succ n ih =>
      intro hn
      obtain ⟨f, values, below⟩ := ih (by omega)
      refine ⟨K.next (n + 1) F, fun i hi => gaps.Y_next (n + 1) F i (by omega) hn h hF hi, fun i hi => ?_⟩
      rw [Function.iterate_succ_apply']
      refine (back_le_back N.reader below i hi).trans ?_
      have := step_lower start gaps (by omega) hF values hi
      rw [le_sub_iff_add_le, le_div_iff₀ u0, mul_comm]
      exact this
  intro i hi
  obtain ⟨f, values, below⟩ := chain 6 le_rfl
  change (back N.reader)^[6 + 1] (firstFunction N.reader F) i ≤ 0
  rw [Function.iterate_succ_apply']
  refine (back_le_back N.reader below i hi).trans ?_
  have step := step_lower start gaps le_rfl hF values hi
  have last : (K.next 7 F i : ℝ) ≤ 2 ^ 59 := by exact_mod_cast gaps.last F i h hF hi
  have half : unit * (1 / 2) = 2 ^ 59 := by norm_num [unit]
  have : unit * back N.reader (fun i => f i / unit - 1 / 2) i ≤ 0 := by
    rw [mul_add, half] at step
    linarith
  exact nonpos_of_mul_nonpos_right this u0

end Growth1324.Upper
