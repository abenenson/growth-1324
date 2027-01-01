module

public import Growth1324.Lower.MaskedJoins.Cut
public import Mathlib.Data.List.Induction

@[expose] public section

/-! Contacts in an interval before a terminal Y. The entering flag of the
X scan says whether the preceding letter was Y. -/
namespace Growth1324.Lower.MaskedJoins
open Growth1324.Forest.Trace TreeGaps
open Growth1324.Forest.Cuts (rank rank_mono)

def xMask : Bool → Bits → Bits
  | _, [] => []
  | _, false :: s => xMask true s
  | b, true :: s => b :: xMask false s

def nextX (s : Bits) : Bool := s[0]?.getD false

def yMask : Bits → Bits
  | [] => []
  | false :: s => nextX s :: yMask s
  | true :: s => yMask s

/-- Insert Y just before the selected opens, without the terminal root. -/
def spell : Bits → Bits
  | [] => []
  | false :: b => true :: spell b
  | true :: b => false :: true :: spell b

variable {b u v s : Bits} {a l i t : Nat}

theorem spell_append (b c : Bits) : spell (b ++ c) = spell b ++ spell c := by
  induction b with
  | nil => rfl
  | cons x b ih => cases x <;> simp [spell, ih]

theorem spell_counts (b : Bits) :
    (spell b).count true = b.length ∧ (spell b).count false = b.count true := by
  induction b with
  | nil => exact ⟨rfl, rfl⟩
  | cons x b ih => cases x <;> simp [spell, ih.1, ih.2]

theorem x_spell (b s : Bits) :
    xMask false (spell b ++ s) = b ++ xMask false s := by
  induction b with
  | nil => rfl
  | cons x b ih => cases x <;> simp [spell, xMask, ih]

theorem y_spell (b s : Bits) :
    yMask (spell b ++ s) = List.replicate (b.count true) true ++ yMask s := by
  induction b with
  | nil => rfl
  | cons x b ih => cases x <;> simp [spell, yMask, nextX, List.replicate_succ, ih]

theorem x_empty (s : Bits) : xMask false (spell s) = s := by
  simpa [xMask] using x_spell s []

theorem spell_injective : Function.Injective spell :=
  Function.LeftInverse.injective x_empty

theorem y_split (u v : Bits) :
    yMask (u ++ false :: v) = yMask u ++ nextX v :: yMask v := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have e : nextX (u ++ false :: v) = nextX u := by cases u <;> rfl
    cases x <;> simp [yMask, ih, e]

theorem spell_of_y (h : yMask u = List.replicate (u.count false) true) :
    ∃ b, u = spell b := by
  induction u using List.twoStepInduction with
  | nil => exact ⟨[], rfl⟩
  | singleton x =>
    cases x
    · simp [yMask, nextX] at h
    · exact ⟨[false], rfl⟩
  | cons_cons x y s ih ih' =>
    cases x
    · cases y
      · simp [yMask, nextX, List.replicate_succ] at h
      · obtain ⟨b, rfl⟩ := ih (by simpa [yMask, nextX, List.replicate_succ] using h)
        exact ⟨true :: b, rfl⟩
    · obtain ⟨b, e⟩ := ih' y (by simpa [yMask] using h)
      exact ⟨false :: b, congrArg (List.cons true) e⟩

theorem spell_start (b v : Bits) :
    (spell b ++ false :: v)[0]? = some false ↔ b = [] ∨ b[0]? = some true := by
  cases b with
  | nil => simp [spell]
  | cons x b => cases x <;> simp [spell]

theorem y_position (o : Occ b true l a) :
    ∃ t, Occ (spell b) false l t ∧ rank (spell b) true t = a := by
  obtain ⟨p, r, rfl, rfl, rfl⟩ := o
  rw [spell_append]
  exact ⟨(spell p).length, ⟨spell p, true :: spell r, rfl, (spell_counts p).2, rfl⟩,
    by rw [rank, List.take_left, (spell_counts p).1]⟩

theorem before_x (o : Occ (spell b) true a i) :
    rank (spell b) false i = rank b true (a+1) := by
  have lt : a < b.length := by
    rw [← (spell_counts b).1]
    obtain ⟨L, R, e, rfl, _⟩ := o
    rw [e, List.count_append, List.count_cons_self]
    omega
  let p := b.take a
  let r := b.drop (a+1)
  have e : b = p ++ b[a] :: r := by
    rw [show b[a] :: r = b.drop a from List.cons_getElem_drop_succ (h := lt)]
    exact (List.take_append_drop _ _).symm
  have len : p.length = a := by simp [p, Nat.min_eq_left lt.le]
  generalize b[a] = x at e
  suffices aux : ∀ (p r : Bits) (x : Bool), Occ (spell (p ++ x :: r)) true p.length i →
      rank (spell (p ++ x :: r)) false i = rank (p ++ x :: r) true (p.length+1) by
    rw [e, ← len] at o ⊢
    exact aux p r x o
  intro P R y h
  rw [spell_append] at h ⊢
  rw [rank, rank, List.take_length_add_append]
  cases y
  · rw [occ_unique h (show Occ (spell P ++ spell (false :: R)) true P.length
        (spell P).length from ⟨spell P, spell R, rfl, (spell_counts P).1, rfl⟩), List.take_left]
    simp [(spell_counts P).2]
  · have d : spell P ++ spell (true :: R) = (spell P ++ [false]) ++ true :: spell R := by
      simp [spell]
    rw [d] at h ⊢
    rw [occ_unique h (show Occ ((spell P ++ [false]) ++ true :: spell R) true P.length
        (spell P ++ [false]).length from
        ⟨_, _, rfl, by simp [(spell_counts P).1], rfl⟩), List.take_left]
    simp [(spell_counts P).2]

end Growth1324.Lower.MaskedJoins
