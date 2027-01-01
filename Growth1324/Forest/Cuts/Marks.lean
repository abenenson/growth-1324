module

public import Growth1324.Forest.Bundle

@[expose] public section

/-! Each projection lists one entry per occurrence of its sign, in rank order.
A matched endpoint carries the actual word inside the pair. -/
namespace Growth1324.Forest.Cuts
open Trace

abbrev Mark := Option Bits
abbrev Marks := List Mark

def Mate (w : Bits) (x : Bool) (i j : Nat) : Prop :=
  if x then Pair w i j else Pair w j i

def Label (w : Bits) (x : Bool) (i : Nat) (a : Mark) : Prop :=
  match a with
  | none => ¬ ∃ j, Mate w x i j
  | some v => ∃ j, Mate w x i j ∧ interior w (min i j) (max i j) = v

variable {w u v : Bits} {x : Bool} {i j k : Nat} {a b : Mark}

theorem Label.unique (ha : Label w x i a) (hb : Label w x i b) : a = b := by
  cases a <;> cases b
  · rfl
  · obtain ⟨j, p, _⟩ := hb
    exact (ha ⟨j, p⟩).elim
  · obtain ⟨j, p, _⟩ := ha
    exact (hb ⟨j, p⟩).elim
  · obtain ⟨j, p, rfl⟩ := ha
    obtain ⟨l, q, rfl⟩ := hb
    have e : j = l := by
      cases x
      · exact Pair.unique_open p q
      · exact Pair.unique_close p q
    rw [e]

theorem exists_label (w : Bits) (x : Bool) (k : Nat) :
    ∃ a, ∀ i, Occ w x k i → Label w x i a := by
  by_cases h : ∃ i, Occ w x k i
  · obtain ⟨i, hi⟩ := h
    suffices ∃ a, Label w x i a by
      obtain ⟨a, ha⟩ := this
      exact ⟨a, fun l hl => occ_unique hi hl ▸ ha⟩
    by_cases m : ∃ j, Mate w x i j
    · obtain ⟨j, p⟩ := m
      exact ⟨some _, j, p, rfl⟩
    · exact ⟨none, m⟩
  · exact ⟨none, fun i hi => (h ⟨i, hi⟩).elim⟩

noncomputable def marks (x : Bool) (w : Bits) : Marks :=
  (List.range (w.count x)).map fun k => (exists_label w x k).choose

@[simp] theorem marks_length (x : Bool) (w : Bits) : (marks x w).length = w.count x := by
  simp [marks]

theorem rank_lt (h : Occ w x k i) : k < w.count x := by
  obtain ⟨l, r, rfl, rfl, _⟩ := h
  simp [List.count_append]

theorem marks_iff (h : Occ w x k i) : (marks x w)[k]? = some a ↔ Label w x i a := by
  have hk := rank_lt h
  have e : (marks x w)[k]? = some (exists_label w x k).choose := by
    rw [List.getElem?_eq_getElem (by simpa using hk)]
    simp [marks]
  rw [e, Option.some.injEq]
  have p := (exists_label w x k).choose_spec i h
  exact ⟨fun e => e ▸ p, p.unique⟩

theorem pair_marks (h : Pair w i j) :
    (marks true w)[(w.take i).count true]? = some (some (interior w i j)) ∧
    (marks false w)[(w.take j).count false]? = some (some (interior w i j)) := by
  constructor
  · apply (marks_iff (occ_iff.mpr ⟨h.ends.1, rfl⟩)).mpr
    exact ⟨j, h, by rw [min_eq_left h.lt.le, max_eq_right h.lt.le]⟩
  · apply (marks_iff (occ_iff.mpr ⟨h.ends.2.1, rfl⟩)).mpr
    exact ⟨i, h, by rw [min_eq_right h.lt.le, max_eq_left h.lt.le]⟩

theorem occ_shift (u v : Bits) (h : Occ w x k i) :
    Occ (u ++ w ++ v) x (u.count x + k) (u.length + i) := by
  obtain ⟨l, r, rfl, rfl, rfl⟩ := h
  exact ⟨u ++ l, r ++ v, by simp, List.count_append, List.length_append⟩

theorem interior_shift (u v : Bits) (hj : j < w.length) :
    interior (u ++ w ++ v) (u.length + i) (u.length + j) = interior w i j := by
  simp only [interior, Nat.add_assoc, Nat.add_sub_add_left, List.append_assoc]
  rw [← List.drop_drop, List.drop_left]
  by_cases h : i < j
  · rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  · simp [show j - (i+1) = 0 by omega]

theorem pair_shift (u v : Bits) (h : Pair w i j) :
    Pair (u ++ w ++ v) (u.length + i) (u.length + j) :=
  (pair_factor_iff u w v h.bound).mpr h

theorem Label.shift (ha : Label w x i a) (u v : Bits)
    (safe : ∀ j, Mate (u ++ w ++ v) x (u.length+i) j →
      u.length ≤ j ∧ j < u.length + w.length) (hi : i < w.length) :
    Label (u ++ w ++ v) x (u.length+i) a := by
  cases a with
  | none =>
    rintro ⟨j, p⟩
    obtain ⟨l, r⟩ := safe j p
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
    apply ha
    refine ⟨j, ?_⟩
    cases x
    · exact (pair_factor_iff u w v hi).mp p
    · exact (pair_factor_iff u w v (show j < w.length by omega)).mp p
  | some t =>
    obtain ⟨j, p, rfl⟩ := ha
    refine ⟨u.length+j, ?_, ?_⟩
    · cases x <;> exact pair_shift u v p
    · have hj : j < w.length := by
        cases x
        · exact lt_trans (Pair.lt p) hi
        · exact Pair.bound p
      rw [Nat.add_min_add_left, Nat.add_max_add_left, interior_shift u v (by omega)]

def Safe (u v : Bits) : Prop :=
  ∀ i j, Pair (u ++ v) i j → i < u.length → j < u.length

theorem Safe.marks_append (h : Safe u v) (x : Bool) :
    marks x (u ++ v) = marks x u ++ marks x v := by
  apply List.ext_getElem
  · simp [List.count_append]
  intro k hk _
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
  rw [marks_length, List.count_append] at hk
  by_cases ku : k < u.count x
  · obtain ⟨i, hi⟩ := occ_exists ku
    have lt := (List.getElem?_eq_some_iff.mp (occ_iff.mp hi).1).choose
    have e := occ_shift [] v hi
    simp only [List.count_nil, List.length_nil, Nat.zero_add, List.nil_append] at e
    conv_rhs => rw [List.getElem?_append_left (by simpa using ku),
      List.getElem?_eq_getElem (by simpa using ku)]
    rw [marks_iff e]
    have lab := (marks_iff hi).mp (List.getElem?_eq_getElem (by simpa using ku))
    have sh := lab.shift [] v (by
      intro j p
      refine ⟨Nat.zero_le _, ?_⟩
      simp only [List.length_nil, Nat.zero_add, List.nil_append] at p ⊢
      cases x
      · exact lt_trans (Pair.lt p) lt
      · exact h i j p lt) lt
    simpa using sh
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ku)
    have kv : k < v.count x := by omega
    obtain ⟨i, hi⟩ := occ_exists kv
    have lt := (List.getElem?_eq_some_iff.mp (occ_iff.mp hi).1).choose
    have e := occ_shift u [] hi
    simp only [List.append_nil] at e
    conv_rhs => rw [List.getElem?_append_right (by simp), marks_length, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (by simpa using kv)]
    rw [marks_iff e]
    have lab := (marks_iff hi).mp (List.getElem?_eq_getElem (by simpa using kv))
    have sh := lab.shift u [] (by
      intro j p
      simp only [List.append_nil] at p
      cases x
      · have a := Pair.lt p
        refine ⟨?_, by omega⟩
        exact le_of_not_gt fun l => (Nat.not_lt_of_le (Nat.le_add_right _ _)) (h _ _ p l)
      · have a := Pair.lt p
        exact ⟨by omega, by simpa using Pair.bound p⟩) lt
    simpa using sh

end Growth1324.Forest.Cuts
