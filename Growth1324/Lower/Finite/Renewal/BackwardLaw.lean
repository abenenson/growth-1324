module

public import Growth1324.Lower.Finite.Renewal.EightySites

/-! # Backwards word law for a finite gap interval

A mark records a gap and representative. A draw adds the rounding outcome.
A stop consumes the actual initial run. At every step the paid total
is at least `Z j` under `Tests`. In predictor applications `Z j` is the product of the rates.
-/
@[expose] public section
namespace Domino.Transport.Gibbs
open Real Finset
noncomputable section

abbrev Gap (N : ℕ) := Fin (N+1)
abbrev Mark (N : ℕ) (ι : Type) := Gap N × ι
abbrev Draw (N : ℕ) (ι : Type) := Mark N ι × Bool

/-- An ordinary initial-run mass and a measure on marked intervals. -/
structure Network (N : ℕ) (ι : Type) where
  Z : Gap N → ℝ
  R : Gap N → ℝ
  M : Gap N → Mark N ι → ℝ
  X : Gap N → Mark N ι → ℝ
  positive : ∀ j, 0 < Z j
  runs : ∀ j, 0 ≤ R j
  marks : ∀ j i, 0 ≤ M j i
  strict : ∀ j i, j ≤ i.1 → M j i = 0
  bounds : ∀ j i, X j i ∈ scores

namespace Network
variable {N : ℕ} {ι : Type} [Fintype ι] (d : Network N ι)

def mass (j : Gap N) (i : Mark N ι) := d.Z i.1 * d.M j i

def Tests : Prop := ∀ j a, d.Z j ≤ 2*d.R j + bill (d.mass j) (d.X j) a

omit [Fintype ι] in
theorem nn (j : Gap N) (i : Mark N ι) : 0 ≤ d.mass j i :=
  mul_nonneg (d.positive _).le (d.marks _ _)

def pivot (j : Gap N) := (center _ _ (d.nn j) (d.bounds j)).choose

theorem pivot_spec (j : Gap N) :
    d.pivot j ∈ scores ∧ moment (d.mass j) (d.X j) (d.pivot j) = 0 :=
  (center _ _ (d.nn j) (d.bounds j)).choose_spec

def diff (j : Gap N) (i : Mark N ι) := d.X j i - d.pivot j
def tilted (j : Gap N) := raw (d.mass j) (d.X j) (d.pivot j)
def den (j : Gap N) := 2*d.R j + total (d.mass j) (d.X j) (d.pivot j)

def stop (j : Gap N) := 2*d.R j / d.den j
def prob (j : Gap N) (a : Draw N ι) := augmented (d.tilted j) (d.diff j) a / d.den j
def ref (j : Gap N) (a : Draw N ι) := d.M j a.1 * (coin (d.diff j a.1)).weight a.2
def cost (j : Gap N) (a : Draw N ι) := reward (d.diff j a.1)
def U (j : Gap N) := rounded (d.diff j)

variable {d}

theorem Tests.paid (h : d.Tests) (j : Gap N) : d.Z j ≤ d.den j := by
  obtain ⟨hs,hz⟩ := d.pivot_spec j
  obtain ⟨a,ha⟩ := nearby _ _ (d.nn j) hs hz
  exact (h j a).trans (add_le_add le_rfl ha)

theorem Tests.pos (h : d.Tests) (j : Gap N) : 0 < d.den j :=
  (d.positive j).trans_le (h.paid j)

theorem Tests.stop_nn (h : d.Tests) (j : Gap N) : 0 ≤ d.stop j :=
  div_nonneg (mul_nonneg (by norm_num) (d.runs j)) (h.pos j).le

theorem Tests.prob_nn (h : d.Tests) (j : Gap N) (a : Draw N ι) : 0 ≤ d.prob j a :=
  div_nonneg (mul_nonneg (raw_nonneg _ _ (d.nn j) _ a.1)
    ((coin (d.diff j a.1)).nonneg a.2)) (h.pos j).le

theorem Tests.normalized (h : d.Tests) (j : Gap N) :
    d.stop j + ∑ a, d.prob j a = 1 := by
  unfold stop prob
  rw [← sum_div,augmented_mass,← add_div]
  exact div_self (h.pos j).ne'

variable (d)

theorem centered (j : Gap N) : avg (d.prob j) (d.U j) = 0 := by
  unfold avg prob
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div]
  change avg (augmented (d.tilted j) (d.diff j)) (rounded (d.diff j)) / _ = _
  rw [augmented_mean]
  change moment (d.mass j) (d.X j) (d.pivot j) / _ = _
  rw [(d.pivot_spec j).2,zero_div]

theorem identity (h : d.Tests) (j : Gap N) (a : Draw N ι) :
    d.prob j a * d.den j =
      d.Z a.1.1 * d.ref j a * exp (d.cost j a) := by
  rw [prob,div_mul_cancel₀ _ (h.pos j).ne']
  unfold augmented tilted raw ref cost diff mass
  ring

theorem earlier {j : Gap N} {a : Draw N ι} (p : d.prob j a ≠ 0) : a.1.1 < j := by
  by_contra! h
  apply p
  simp [prob,augmented,tilted,raw,mass,d.strict j a.1 h]

def law : Gap N → List (Draw N ι) → ℝ
  | j, [] => d.stop j
  | j, a :: w => d.prob j a * law a.1.1 w

def reference : Gap N → List (Draw N ι) → ℝ
  | j, [] => d.R j
  | j, a :: w => d.ref j a * reference a.1.1 w

def expense : Gap N → List (Draw N ι) → ℝ
  | _, [] => 0
  | j, a :: w => d.cost j a + expense a.1.1 w

variable {d}

theorem Tests.law_nn (h : d.Tests) (j : Gap N) (w : List (Draw N ι)) : 0 ≤ d.law j w := by
  induction w generalizing j with
  | nil => exact h.stop_nn j
  | cons a w ih => exact mul_nonneg (h.prob_nn j a) (ih _)

theorem length_le (j : Gap N) (w : List (Draw N ι)) (p : d.law j w ≠ 0) :
    w.length ≤ j.val := by
  induction w generalizing j with
  | nil => exact Nat.zero_le _
  | cons a w ih =>
    rw [law] at p
    have he := d.earlier (left_ne_zero_of_mul p)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih _ (right_ne_zero_of_mul p)) he)

theorem Tests.telescope (h : d.Tests) (j : Gap N) (w : List (Draw N ι)) :
    d.law j w * d.Z j ≤ 2*d.reference j w * exp (d.expense j w) := by
  induction w generalizing j with
  | nil =>
    rw [law,reference,expense,exp_zero,mul_one]
    refine (mul_le_mul_of_nonneg_left (h.paid j) (h.stop_nn j)).trans_eq ?_
    rw [stop,div_mul_cancel₀ _ (h.pos j).ne']
  | cons a w ih =>
    have hn : 0 ≤ d.ref j a := mul_nonneg (d.marks j a.1) ((coin _).nonneg _)
    rw [law,reference,expense,exp_add]
    calc
      _ = d.prob j a * d.Z j * d.law a.1.1 w := by ring
      _ ≤ d.prob j a * d.den j * d.law a.1.1 w :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.paid j) (h.prob_nn j a))
          (h.law_nn _ _)
      _ = d.ref j a * exp (d.cost j a) * (d.law a.1.1 w * d.Z a.1.1) := by
        rw [d.identity h j a]
        ring
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left (ih a.1.1)
          (mul_nonneg hn (exp_pos (d.cost j a)).le)]

/-- The word log bound, with no division by a null-path probability. -/
theorem Tests.word (h : d.Tests) (j : Gap N) (w : List (Draw N ι))
    (p : 0 < d.law j w) :
    log (d.Z j) - log 2 - d.expense j w ≤ log (d.reference j w / d.law j w) := by
  have e := h.telescope j w
  have pp := (mul_pos p (d.positive j)).trans_le e
  have hw : 0 < d.reference j w := by
    have g := pos_of_mul_pos_left pp (exp_pos _).le
    linarith only [g]
  rw [Real.le_log_iff_exp_le (div_pos hw p),exp_sub,exp_sub,exp_log (d.positive j),
    exp_log (by norm_num : (0:ℝ) < 2)]
  field_simp
  linarith only [e]

end Network
end
end Domino.Transport.Gibbs
