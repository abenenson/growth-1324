module

public import Growth1324.Lower.JoiningCell.RealSolution

/-! # Restore the two self interactions in the connector equation

Values are scaled by `unit`. The first excluded summand is a tie at
the destination and gap zero. When the first profile ends on a complete
root, the other excluded summand contains the full child interval.
-/
@[expose] public section
namespace Domino.Checker.Direct
open Finset
noncomputable section

def Normal (a : Code) := clip a 1 = a
def Whole (a : Code) := Normal a ∧ width a a.length = a.length

theorem Normal.full {a : Code} (ha : Normal a) : part a 0 a.length = a := by
  simpa [part,Normal] using ha

theorem Normal.bound {a : Code} (ha : Normal a) : width a a.length ≤ a.length := by
  have aux (p : Code) (k : Nat) (i : Nat) : ((clip p k)[i]?).getD 0 ≤ i+k := by
    induction p generalizing k i with
    | nil => simp [clip]
    | cons x xs ih =>
      cases i with
      | zero => simp [clip]
      | succ i => simpa [clip,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (k+1) i
  unfold width
  split
  · omega
  have e := aux a 1 (a.length-1)
  rw [show clip a 1 = a from ha] at e
  simp only [beq_iff_eq] at *
  omega

namespace Values
variable {a b : Code} {w : Values} {g : ℕ} {r : ℝ}

def splitTerm (w : Values) (a b : Code) (i v : ℕ) :=
  w.last (a.take i) (part b v b.length) *
    w.total (part a (max i (a.length-width a a.length)) a.length)
      (part b (v-width b v) v)

def raw (w : Values) (a b : Code) :=
  ∑ i ∈ range (a.length+1), ∑ v ∈ range (b.length+1), w.splitTerm a b i v

def rest (w : Values) (a b : Code) :=
  ∑ i ∈ range (a.length+1), ∑ v ∈ range (b.length+1), w.product a b i v

private theorem sum_list (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

theorem step_as_sum :
    w.step g r a b =
      (if width a a.length == a.length then w.rest a b + w.total (prev a) b*r else w.rest a b) /
        divisor g r (width a a.length == a.length) := by
  simp only [step,rest,sum_list]

private theorem split_eq (init : w.total [] [] = r) (nil : w.last [] [] = r)
    (ha : Normal a)
    (ne : a ≠ []) (hb : Whole b) (i v : ℕ) :
    w.splitTerm a b i v = w.product a b i v +
      (if i = a.length then if v = 0 then w.last a b * r else 0 else 0) +
      (if i = 0 then if v = b.length then
        if width a a.length = a.length then r * w.total a b else 0 else 0 else 0) := by
  have hm := List.length_pos_iff.mpr ne
  have he : a.length-width a a.length = 0 ↔ width a a.length = a.length := by
    have := ha.bound
    omega
  unfold product splitTerm
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,he]
  by_cases h : i = a.length ∧ v = 0
  · obtain ⟨rfl,rfl⟩ := h
    simp [hm.ne',hb.1.full,
      show part a a.length a.length = [] by simp [part,clip],
      show part b 0 0 = [] by simp [part,clip],init]
  by_cases h' : (width a a.length = a.length ∧ i = 0) ∧ v = b.length
  · obtain ⟨⟨full,rfl⟩,rfl⟩ := h'
    simp [hm.ne,full,hb.2,ha.full,hb.1.full,
      show part b b.length b.length = [] by simp [part,clip],nil]
  rw [ite_eq_right (not_or.mpr ⟨h,h'⟩)]
  grind

theorem raw_eq (init : w.total [] [] = r) (nil : w.last [] [] = r)
    (ha : Normal a) (ne : a ≠ []) (hb : Whole b) :
    w.raw a b = w.rest a b + w.last a b*r +
      (if width a a.length = a.length then r*w.total a b else 0) := by
  unfold raw rest
  simp_rw [split_eq init nil ha ne hb]
  simp [sum_add_distrib,sum_ite_irrel]

theorem split_root (law : Recurrence w g r) (root : SmallRoot g r)
    (ha : Normal a) (ne : a ≠ []) (hb : Whole b) :
    w.last a b * g = w.raw a b := by
  rw [raw_eq law.init ((law.null []).trans law.init) ha ne hb,law.accum a b ne]
  have hd := law.diff a b ne
  rw [step_as_sum,divisor] at hd
  have := root.small
  have := root.pos
  by_cases full : width a a.length = a.length
  · simp only [full,beq_self_eq_true,ite_true] at hd ⊢
    rw [eq_div_iff (by linarith : (g:ℝ)-(r+r) ≠ 0)] at hd
    linarith
  · simp only [beq_iff_eq,full,ite_false] at hd ⊢
    rw [eq_div_iff (by linarith : (g:ℝ)-r ≠ 0)] at hd
    linarith

end Values
end
end Domino.Checker.Direct
