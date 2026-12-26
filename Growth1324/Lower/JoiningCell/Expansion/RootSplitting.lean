module

public import Growth1324.Lower.JoiningCell.Expansion.SelfTerms

/-! # Stability of interval profiles under root splitting -/
@[expose] public section
namespace Domino.Checker.Direct

variable {a b : Code} {i j k : ℕ}

theorem whole_nil : Whole [] := ⟨rfl,rfl⟩

theorem Normal.take (ha : Normal a) (i : ℕ) : Normal (a.take i) := by
  have eq (p : Code) (i k : ℕ) : clip (p.take i) k = (clip p k).take i := by
    induction p generalizing i k with
    | nil => simp [clip]
    | cons x p ih => cases i <;> simp [clip,ih]
  rw [Normal,eq,show clip a 1 = a from ha]

theorem normal_part (a : Code) (i j : ℕ) : Normal (part a i j) := by
  have hh (p : Code) (k : ℕ) : clip (clip p k) k = clip p k := by
    induction p generalizing k with
    | nil => rfl
    | cons x p ih => simp [clip,ih]
  exact hh _ _

theorem length_part (a : Code) (i j : ℕ) :
    (part a i j).length = min (j-i) (a.length-i) := by
  have e (p : Code) (k : ℕ) : (clip p k).length = p.length := by
    induction p generalizing k with
    | nil => rfl
    | cons x p ih => simp [clip,ih]
  simp [part,e]

theorem width_part (a : Code) (i j k : ℕ) (hk : k ≤ j-i) :
    width (part a i j) k = min (width a (i+k)) k := by
  have e (p : Code) (k n : ℕ) :
      ((clip p k)[n]?).getD 0 = min (p[n]?.getD 0) (k+n) := by
    induction p generalizing k n with
    | nil => simp [clip]
    | cons x p ih =>
      cases n with
      | zero => simp [clip]
      | succ n => simp [clip,ih,Nat.add_comm,Nat.add_left_comm]
  cases k with
  | zero => simp [width]
  | succ k =>
    simp only [width,part,beq_iff_eq,Nat.succ_ne_zero,ite_false,Nat.add_succ,
      Nat.succ_sub_one,e,List.getElem?_take_of_lt (show k < j-i from hk),List.getElem?_drop]
    rw [Nat.add_comm 1 k]

theorem whole_part (a : Code) (hi : i ≤ j) (hj : j ≤ a.length)
    (h : j-i ≤ width a j) : Whole (part a i j) := by
  refine ⟨normal_part _ _ _,?_⟩
  rw [length_part,min_eq_left (by omega),width_part _ _ _ _ le_rfl,Nat.add_sub_of_le hi,
    min_eq_right h]

theorem Whole.drop (h : Whole b) (hi : i ≤ b.length) :
    Whole (part b i b.length) :=
  whole_part _ hi le_rfl (by rw [h.2]; omega)

theorem whole_child (a : Code) (hj : j ≤ a.length) :
    Whole (part a (j-width a j) j) := whole_part a (by omega) hj (by omega)

theorem prev_short (ha : a ≠ []) : (prev a).length < a.length := by
  have := List.length_pos_iff.mpr ha
  simp only [prev,List.length_take]
  omega

namespace Values
noncomputable section
open Finset

def Positive (w : Values) := ∀ a b, 0 ≤ w.total a b ∧ 0 ≤ w.last a b

variable {w : Values} {g : ℕ} {r : ℝ}

theorem Positive.step_nonneg (hp : w.Positive) (hr : SmallRoot g r) (a b : Code) :
    0 ≤ w.step g r a b := by
  have hs : 0 ≤ w.rest a b := by
    refine sum_nonneg fun i _ ↦ sum_nonneg fun v _ ↦ ?_
    unfold product
    dsimp only
    split
    · exact le_rfl
    · exact mul_nonneg (hp _ _).2 (hp _ _).1
  rw [step_as_sum]
  apply div_nonneg
  · split
    · exact add_nonneg hs (mul_nonneg (hp _ _).1 hr.pos.le)
    · exact hs
  · unfold divisor
    split <;> linarith [hr.pos,hr.small]
/-- For a small root, both entries of the real solution are nonnegative on every pair of codes. -/
theorem positive (hr : SmallRoot g r) : (solution g r).Positive := by
  have hs (i : ℕ) : (stage g r i).Positive := by
    induction i with
    | zero => exact fun _ _ ↦ ⟨le_rfl,le_rfl⟩
    | succ i ih =>
      have hn (a b : Code) : 0 ≤ (stage g r i).nextTotal g r a b := by
        unfold nextTotal
        split
        · exact hr.pos.le
        · exact add_nonneg (ih _ _).1 (ih.step_nonneg hr _ _)
      intro a b
      rw [stage]
      simp only [advance]
      split
      · exact ⟨hn _ _,hn _ _⟩
      · exact ⟨hn _ _,ih.step_nonneg hr _ _⟩
  exact fun a b ↦ hs (a.length+b.length+1) a b

end
end Values
end Domino.Checker.Direct
