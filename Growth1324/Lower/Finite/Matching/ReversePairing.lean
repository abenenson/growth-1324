module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

/-! # Reverse pairing of finite streams

A stream is a finite law on complete paths. Its history at stage i is known
before draw i. Draws can be dependent, and paths can record arbitrary extra
data, such as stopping decisions and rounding. The interaction at i uses
the draw at k-1-i on the opposite path.

The explicit centered density avoids a choice of optimal transport plans.
The stream assumptions include refining histories, visible draws, conditional centering and class bounds. These
give the coupling identities, with `0 ≤ c < 16/15` used for nonnegativity.
-/
@[expose] public section
namespace Domino.Reverse
open Finset
noncomputable section

/-- A centered class on each of the first k draws, with finite history codes. -/
structure Stream (α : Type) [Fintype α] (k : ℕ) where
  mass : α → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1
  past : ℕ → α → ℕ
  refine : ∀ {i j x y}, i ≤ j → past j x = past j y → past i x = past i y
  draw : ℕ → α → ℝ
  visible : ∀ {i x y}, i < k → past (i+1) x = past (i+1) y → draw i x = draw i y
  bounds : ∀ i < k, ∀ x, -(3/4) ≤ draw i x ∧ draw i x ≤ 5/4
  center : ∀ i < k, ∀ h, ∑ x with past i x = h, mass x * draw i x = 0

variable {α β : Type} [Fintype α] [Fintype β] {k : ℕ}
variable (A : Stream α k) (B : Stream β k) (c : ℝ)

/-- A test determined by the history before a given draw. -/
def Seen (i : ℕ) (f : α → ℝ) := ∀ ⦃x y⦄, A.past i x = A.past i y → f x = f y

/-- Interaction at a pair of draws in physical order. -/
def factor (i : ℕ) (x : α) (y : β) :=
  1 + c * A.draw i x * B.draw (k-1-i) y

/-- Product over a half-open interval of indices of the first stream. -/
def block (a b : ℕ) (x : α) (y : β) :=
  ∏ i ∈ Ico a b, factor A B c i x y

/-- Joint mass after reweighting the independent path laws. -/
def joint (x : α) (y : β) := A.mass x * B.mass y * block A B c 0 k x y

theorem Seen.mono {i j : ℕ} {f : α → ℝ} (hf : Seen A i f) (h : i ≤ j) :
    Seen A j f := fun _ _ he ↦ hf (A.refine h he)

/-- Centering survives multiplication by any function of the pre-draw history. -/
theorem weighted_zero {i : ℕ} (hi : i < k) {f : α → ℝ} (hf : Seen A i f) :
    ∑ x, A.mass x * f x * A.draw i x = 0 := by
  rw [← sum_fiberwise_of_maps_to (g := A.past i) (t := univ.image (A.past i))
    (fun x hx ↦ mem_image_of_mem _ hx)]
  refine sum_eq_zero fun h hh ↦ ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp hh
  rw [← mul_zero (f x),← A.center i hi (A.past i x),mul_sum]
  refine sum_congr rfl fun y hy ↦ ?_
  rw [hf (mem_filter.mp hy).2]
  ring

private theorem peel {i : ℕ} (hi : i < k) {f : α → ℝ} (hf : Seen A i f) (z : ℝ) :
    ∑ x, A.mass x * f x * (1 + z * A.draw i x) = ∑ x, A.mass x * f x := by
  simp only [mul_add,mul_one,← mul_assoc, mul_right_comm (_ * _) z, sum_add_distrib,
    ← sum_mul,weighted_zero A hi hf, zero_mul,add_zero]

theorem factor_bounds (hc : 0 ≤ c) {i : ℕ} (hi : i < k) (x : α) (y : β) :
    1 - 15/16*c ≤ factor A B c i x y ∧ factor A B c i x y ≤ 1 + 25/16*c := by
  obtain ⟨l,u⟩ := A.bounds i hi x
  obtain ⟨p,q⟩ := B.bounds (k-1-i) (by omega) y
  have lo : -(15/16) ≤ A.draw i x * B.draw (k-1-i) y := by
    rcases le_total 0 (A.draw i x) with h|h
    · nlinarith [mul_le_mul_of_nonneg_left p h]
    nlinarith [mul_le_mul_of_nonpos_left q h]
  have up : A.draw i x * B.draw (k-1-i) y ≤ 25/16 := by
    rcases le_total 0 (A.draw i x) with h|h
    · nlinarith [mul_le_mul_of_nonneg_left q h]
    nlinarith [mul_le_mul_of_nonpos_left p h]
  unfold factor
  constructor <;> linarith [mul_le_mul_of_nonneg_left lo hc,mul_le_mul_of_nonneg_left up hc]

theorem factor_pos (hc : 0 ≤ c) (hu : c < 16/15) {i : ℕ} (hi : i < k)
    (x : α) (y : β) : 0 < factor A B c i x y :=
  lt_of_lt_of_le (by linarith) (factor_bounds A B c hc hi x y).1

theorem joint_nonneg (hc : 0 ≤ c) (hu : c < 16/15) (x : α) (y : β) :
    0 ≤ joint A B c x y :=
  mul_nonneg (mul_nonneg (A.nonneg x) (B.nonneg y))
    (prod_nonneg fun _ hi ↦ (factor_pos A B c hc hu (mem_Ico.mp hi).2 x y).le)

private theorem clear_right {a m n : ℕ} (ha : a ≤ m) (hm : m ≤ n) (hn : n ≤ k)
    (y : β) {f : α → ℝ} (hf : Seen A m f) :
    ∑ x, A.mass x * (f x * block A B c a n x y) =
      ∑ x, A.mass x * (f x * block A B c a m x y) := by
  induction n,hm using Nat.le_induction with
  | base => rfl
  | succ n hm ih =>
    rw [← ih (by omega)]
    have seen : Seen A n (fun x ↦ f x * block A B c a n x y) := by
      intro x x' he
      dsimp only
      rw [hf (A.refine hm he)]
      refine congrArg (_ * ·) (prod_congr rfl fun j hj ↦ ?_)
      have h := (mem_Ico.mp hj).2
      rw [factor,factor,A.visible (show j < k by omega) (A.refine h he)]
    refine Eq.trans (sum_congr rfl fun x _ ↦ ?_) (peel A (by omega) seen
      (c * B.draw (k-1-n) y))
    dsimp only [block]
    rw [prod_Ico_succ_top (ha.trans hm),factor]
    ring

private theorem clear_left {a m n : ℕ} (ha : a ≤ m) (hm : m ≤ n) (hn : n ≤ k)
    (x : α) {f : β → ℝ} (hf : Seen B (k-m) f) :
    ∑ y, B.mass y * (f y * block A B c a n x y) =
      ∑ y, B.mass y * (f y * block A B c m n x y) := by
  induction ha using Nat.decreasingInduction with
  | self => rfl
  | of_succ a ha ih =>
    rw [← ih]
    have seen : Seen B (k-1-a) (fun y ↦ f y * block A B c (a+1) n x y) := by
      intro y y' he
      dsimp only
      rw [hf (B.refine (by omega) he)]
      refine congrArg (_ * ·) (prod_congr rfl fun j hj ↦ ?_)
      obtain ⟨l,u⟩ := mem_Ico.mp hj
      rw [factor,factor,B.visible (show k-1-j < k by omega) (B.refine (by omega) he)]
    refine Eq.trans (sum_congr rfl fun y _ ↦ ?_) (peel B (by omega) seen (c * A.draw a x))
    dsimp only [block]
    rw [prod_eq_prod_Ico_succ_bot (show a < n by omega),factor]
    ring

theorem average_right (x : α) : ∑ y, B.mass y * block A B c 0 k x y = 1 := by
  have eq := clear_left A B c (Nat.zero_le k) le_rfl le_rfl x
    (f := fun _ ↦ 1) (fun _ _ _ ↦ rfl)
  simp only [one_mul,block,Ico_self,prod_empty,mul_one,B.total] at eq
  exact eq

theorem average_left (y : β) : ∑ x, A.mass x * block A B c 0 k x y = 1 := by
  have eq := clear_right A B c (le_refl 0) (Nat.zero_le k) le_rfl y
    (f := fun _ ↦ 1) (fun _ _ _ ↦ rfl)
  simp only [one_mul,block,Ico_self,prod_empty,mul_one,A.total] at eq
  exact eq

/-- Each marginal is unchanged, even with dependence between draws on one path. -/
theorem left_mass (x : α) : ∑ y, joint A B c x y = A.mass x := by
  simp only [joint,mul_assoc,← mul_sum,average_right,mul_one]

theorem right_mass (y : β) : ∑ x, joint A B c x y = B.mass y := by
  simp only [joint,mul_comm (A.mass _) (B.mass _),mul_assoc,← mul_sum,average_left,mul_one]

theorem total_mass : ∑ x, ∑ y, joint A B c x y = 1 := by
  simp only [left_mass,A.total]

/-- All factors outside the overlap of two observed prefixes integrate to one. -/
theorem overlap {a b : ℕ} (ha : a ≤ b) (hb : b ≤ k)
    (F : α → β → ℝ) (hf : ∀ y, Seen A b (fun x ↦ F x y))
    (hg : ∀ x, Seen B (k-a) (F x)) :
    ∑ x, ∑ y, joint A B c x y * F x y =
      ∑ x, ∑ y, A.mass x * B.mass y * block A B c a b x y * F x y := by
  calc
    _ = ∑ x, ∑ y, A.mass x * B.mass y * block A B c 0 b x y * F x y := by
      unfold joint
      rw [sum_comm,sum_comm (f := fun x y ↦
        A.mass x * B.mass y * block A B c 0 b x y * F x y)]
      refine sum_congr rfl fun y _ ↦ ?_
      convert congrArg (B.mass y * ·) (clear_right A B c (Nat.zero_le b) hb le_rfl y (hf y))
        using 1 <;> rw [mul_sum] <;> refine sum_congr rfl fun x _ ↦ ?_ <;> ring
    _ = _ := by
      refine sum_congr rfl fun x _ ↦ ?_
      convert congrArg (A.mass x * ·) (clear_left A B c (Nat.zero_le a) ha hb x (hg x))
        using 1 <;> rw [mul_sum] <;> refine sum_congr rfl fun y _ ↦ ?_ <;> ring

/-- Two histories at a cut between consecutive pairs have the product law. -/
theorem independent {i : ℕ} (hi : i ≤ k) (F : α → β → ℝ)
    (hf : ∀ y, Seen A i (fun x ↦ F x y)) (hg : ∀ x, Seen B (k-i) (F x)) :
    ∑ x, ∑ y, joint A B c x y * F x y =
      ∑ x, ∑ y, A.mass x * B.mass y * F x y := by
  simpa [block] using overlap A B c le_rfl hi F hf hg

/-- For observations through both current draws only their common density survives. -/
theorem through_pair {i : ℕ} (hi : i < k) (F : α → β → ℝ)
    (hf : ∀ y, Seen A (i+1) (fun x ↦ F x y)) (hg : ∀ x, Seen B (k-i) (F x)) :
    ∑ x, ∑ y, joint A B c x y * F x y =
      ∑ x, ∑ y, A.mass x * B.mass y * factor A B c i x y * F x y := by
  simpa [block] using overlap A B c (Nat.le_succ i) hi F hf hg

/-- In particular the histories immediately before a matched pair are independent. -/
theorem histories {i : ℕ} (hi : i < k) (F : α → β → ℝ)
    (hf : ∀ y, Seen A i (fun x ↦ F x y)) (hg : ∀ x, Seen B (k-1-i) (F x)) :
    ∑ x, ∑ y, joint A B c x y * F x y =
      ∑ x, ∑ y, A.mass x * B.mass y * F x y :=
  independent A B c hi.le F hf (fun x ↦ Seen.mono B (hg x) (by omega))

/-- Evaluate a path payoff less the full log density by separate pair calculations. -/
theorem payoff (hc : 0 ≤ c) (hu : c < 16/15) (F : ℕ → α → β → ℝ)
    (hf : ∀ i < k, ∀ y, Seen A (i+1) (fun x ↦ F i x y))
    (hg : ∀ i < k, ∀ x, Seen B (k-i) (F i x)) :
    (∑ x, ∑ y, joint A B c x y * ((∑ i ∈ range k, F i x y) -
      Real.log (block A B c 0 k x y))) =
    ∑ i ∈ range k, ∑ x, ∑ y, A.mass x * B.mass y * factor A B c i x y *
      (F i x y - Real.log (factor A B c i x y)) := by
  have logs (x : α) (y : β) :
      Real.log (block A B c 0 k x y) = ∑ i ∈ range k, Real.log (factor A B c i x y) := by
    rw [block,Nat.Ico_zero_eq_range,Real.log_prod]
    exact fun _ hi ↦ (factor_pos A B c hc hu (mem_range.mp hi) x y).ne'
  let T (i : ℕ) (x : α) (y : β) := F i x y - Real.log (factor A B c i x y)
  have h (i : ℕ) (hi : i < k) := through_pair A B c hi (T i)
  simp only [logs,← sum_sub_distrib,mul_sum]
  conv_lhs =>
    enter [2,x]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i h' ↦ ?_
  have hi := mem_range.mp h'
  apply h i hi
  · intro y x x' he
    dsimp only [T,factor]
    rw [show F i x y = F i x' y from hf i hi y he,A.visible hi he]
  intro x y y' he
  dsimp only [T,factor]
  rw [hg i hi x he,B.visible (show k-1-i < k by omega) (B.refine (by omega) he)]

end
end Domino.Reverse
