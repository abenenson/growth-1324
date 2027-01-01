module

public import Growth1324.Forest.Trace

@[expose] public section

/-! The two contours and their join. Positions count letters strictly to the left. -/

namespace Growth1324.Forest.Bundle
open Trace

inductive Letter where
  | a | b | c | d
  deriving DecidableEq

open Letter
abbrev Letters := List Letter
abbrev View := Letter → Option Bool

def left : View
  | a => some true
  | b => some false
  | _ => none

def right : View
  | c => some true
  | d => some false
  | _ => none

def join : View
  | a => some true
  | d => some false
  | _ => none

abbrev row (f : View) (w : Letters) : Bits := w.filterMap f

structure Triple where
  first : Bits
  second : Bits
  shuffle : Bits

def project (w : Letters) : Triple := ⟨row left w, row right w, row join w⟩

def Agree (t : Triple) : Prop :=
  t.first.count true = t.shuffle.count true ∧
  t.second.count false = t.shuffle.count false

def Complete (t : Triple) : Prop := Agree t ∧ Balanced t.first ∧ Balanced t.second

def track (t : Triple) (x : Bool) : Bits := if x then t.first else t.second

def Aligned (t : Triple) (x : Bool) (s i : Nat) : Prop :=
  ∃ k, Occ t.shuffle x k s ∧ Occ (track t x) x k i

theorem Agree.align {t : Triple} (h : Agree t) {x : Bool} {s : Nat}
    (hs : t.shuffle[s]? = some x) : ∃! i, Aligned t x s i := by
  have eq : t.shuffle.count x = (track t x).count x := by
    cases x
    · exact h.2.symm
    · exact h.1.symm
  obtain ⟨i, hi, uniq⟩ := align_position eq hs
  refine ⟨i, ⟨_, occ_iff.mpr ⟨hs, rfl⟩, occ_iff.mpr hi⟩, ?_⟩
  rintro j ⟨k, a₁, a₂⟩
  exact uniq j ⟨(occ_iff.mp a₂).1, (occ_iff.mp a₂).2.trans (occ_iff.mp a₁).2.symm⟩

theorem agree_project (w : Letters) : Agree (project w) := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons x w ih =>
    simp only [Agree, project, row] at ih ⊢
    cases x <;> simp [List.filterMap_cons, left, right, join, ih.1, ih.2]

def cut (f : View) (w : Letters) (i : Nat) := (row f (w.take i)).length

variable {w : Letters} {f : View} {i j : Nat} {x : Letter} {v : Bool}

theorem cut_end (f : View) (w : Letters) : cut f w w.length = (row f w).length := by
  simp [cut]

theorem cut_take (f : View) (w : Letters) (i : Nat) :
    (row f w).take (cut f w i) = row f (w.take i) := by
  unfold cut
  conv => lhs; arg 2; rw [← List.take_append_drop i w]
  unfold row
  rw [List.filterMap_append, List.take_left]

theorem cut_step (f : View) (hx : w[i]? = some x) :
    cut f w (i+1) = cut f w i + (f x).toList.length := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  unfold cut row
  rw [← List.take_concat_get' w i hi, List.filterMap_append, List.length_append]
  cases h : f w[i] <;> simp [h]

theorem cut_mono (f : View) (w : Letters) (h : i ≤ j) : cut f w i ≤ cut f w j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    by_cases hj : j < w.length
    · rw [cut_step f (List.getElem?_eq_getElem hj)]
      omega
    · have eq : w.take (j+1) = w.take j := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      unfold cut at *
      rwa [eq]

theorem cut_bound (f : View) (w : Letters) (i : Nat) : cut f w i ≤ (row f w).length := by
  have h := congrArg List.length (cut_take f w i)
  rw [List.length_take] at h
  exact le_trans (le_of_eq h.symm) (Nat.min_le_right _ _)

theorem project_at (hx : w[i]? = some x) (hv : f x = some v) :
    (row f w)[cut f w i]? = some v := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  unfold cut
  conv => lhs; arg 1; rw [← List.take_append_drop i w]
  rw [row, List.filterMap_append, List.getElem?_append_right le_rfl, Nat.sub_self,
    ← List.cons_getElem_drop_succ (h := hi)]
  simp only [List.filterMap_cons, hv]
  rfl

theorem cut_lt (hx : w[i]? = some x) (hv : f x = some v) (h : i < j) :
    cut f w i < cut f w j := by
  have le := cut_mono f w h
  rw [cut_step f hx, hv] at le
  exact le

theorem lift_at (h : (row f w)[j]? = some v) :
    ∃ i x, w[i]? = some x ∧ f x = some v ∧ cut f w i = j := by
  induction w generalizing j with
  | nil => simp [row] at h
  | cons y w ih =>
    cases e : f y with
    | none =>
      obtain ⟨i, x, a₁, a₂, a₃⟩ := ih (j := j) (by simpa [row, e] using h)
      exact ⟨i+1, x, a₁, a₂, by simpa [cut, row, e] using a₃⟩
    | some u =>
      cases j with
      | zero => exact ⟨0, y, rfl, by simpa [row, e] using h, rfl⟩
      | succ j =>
        obtain ⟨i, x, a₁, a₂, a₃⟩ := ih (j := j) (by simpa [row, e] using h)
        exact ⟨i+1, x, a₁, a₂, by simp [cut, row, e] at a₃ ⊢; exact a₃⟩

theorem align_a (h : w[i]? = some a) :
    Aligned (project w) true (cut join w i) (cut left w i) := by
  refine ⟨_, occ_iff.mpr ⟨project_at h (f := join) rfl, rfl⟩, occ_iff.mpr ⟨?_, ?_⟩⟩
  · exact project_at h (f := left) rfl
  change ((row left w).take _).count true = ((row join w).take _).count true
  rw [cut_take, cut_take]
  exact (agree_project _).1

theorem align_d (h : w[i]? = some d) :
    Aligned (project w) false (cut join w i) (cut right w i) := by
  refine ⟨_, occ_iff.mpr ⟨project_at h (f := join) rfl, rfl⟩, occ_iff.mpr ⟨?_, ?_⟩⟩
  · exact project_at h (f := right) rfl
  change ((row right w).take _).count false = ((row join w).take _).count false
  rw [cut_take, cut_take]
  exact (agree_project _).2

theorem lift_aligned {s : Nat} (h : Aligned (project w) v s i) :
    ∃ k, w[k]? = some (if v then a else d) ∧ cut join w k = s ∧
      cut (if v then left else right) w k = i := by
  obtain ⟨_, hs, _⟩ := id h
  have pos := (occ_iff.mp hs).1
  obtain ⟨k, y, hy, he, rfl⟩ := lift_at (w := w) (f := join) pos
  refine ⟨k, ?_, rfl, (agree_project w |>.align pos).unique ?_ h⟩
  · cases y <;> cases v <;> simp_all [join]
  · cases y <;> cases v <;> simp only [join] at he <;> try contradiction
    · exact align_a hy
    · exact align_d hy

end Growth1324.Forest.Bundle
