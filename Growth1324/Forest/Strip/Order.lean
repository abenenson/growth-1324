module

public import Growth1324.Forest.Strip.Tracks

@[expose] public section

/-! A simultaneous order for prescribed two-row words. Insert a new row
into gaps of the last row. Earlier two-row orders are preserved verbatim. -/

namespace Growth1324.Forest.Strip
open Trace Bundle Letter

abbrev Events := List (ℕ × Bool)

def Within (D : ℕ) (w : Events) : Prop := ∀ x ∈ w, x.1 < D

def rows (w : Events) (i : ℕ) : Bits :=
  w.filterMap (fun x => if x.1 = i then some x.2 else none)

def pairs (w : Events) (i : ℕ) : Letters :=
  w.filterMap (fun x =>
    if x.1 = i then some (if x.2 then Letter.a else b)
    else if x.1 = i+1 then some (if x.2 then c else d) else none)

def links (w : Events) (i : ℕ) : Bits := row Bundle.join (pairs w i)

variable {D i : ℕ} {w v : Events}

theorem within_cons {x : ℕ × Bool} :
    Within D (x::w) ↔ x.1 < D ∧ Within D w := by simp [Within]

theorem within_append : Within D (w ++ v) ↔ Within D w ∧ Within D v := by
  simp [Within, or_imp, forall_and]

theorem rows_cons (x : ℕ) (y : Bool) (w : Events) (i : ℕ) :
    rows ((x,y)::w) i = if x = i then y :: rows w i else rows w i := by
  by_cases e : x = i <;> simp [rows, e]

theorem pairs_cons (x : ℕ) (y : Bool) (w : Events) (i : ℕ) :
    pairs ((x,y)::w) i = if x = i then (if y then Letter.a else b) :: pairs w i
      else if x = i+1 then (if y then c else d) :: pairs w i else pairs w i := by
  by_cases e : x = i
  · simp [pairs, e]
  · by_cases f : x = i+1 <;> simp [pairs, e, f]

theorem pair_rows (w : Events) (i : ℕ) :
    row left (pairs w i) = rows w i ∧ row right (pairs w i) = rows w (i+1) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons x w ih =>
    obtain ⟨x,y⟩ := x
    rw [pairs_cons, rows_cons, rows_cons]
    unfold row at *
    by_cases e : x = i
    · subst x
      cases y <;> simp [List.filterMap_cons, left, right, ih.1, ih.2]
    · by_cases f : x = i+1
      · subst x
        cases y <;> simp [List.filterMap_cons, left, right, ih.1, ih.2]
      · simpa only [ite_eq_right e, ite_eq_right f] using ih

theorem pair_project (w : Events) (i : ℕ) :
    Bundle.project (pairs w i) = triple (rows w) (links w) i := by
  simp only [Bundle.project, triple, (pair_rows w i).1, (pair_rows w i).2, links]

theorem size_rows (hw : Within D w) : size D (rows w) = w.length := by
  induction w with
  | nil => simp [size, rows]
  | cons x w ih =>
    obtain ⟨x,y⟩ := x
    obtain ⟨hx,h⟩ := within_cons.mp hw
    change x < D at hx
    have step (i : ℕ) : (rows ((x,y)::w) i).length =
        (rows w i).length + if x = i then 1 else 0 := by
      by_cases e : x = i <;> simp [rows_cons, e]
    unfold size at *
    simp only [step, Finset.sum_add_distrib, ih h, List.length_cons]
    simp [hx]

def Retains (i : ℕ) (z w : Events) : Prop :=
  (∀ j ≤ i, rows z j = rows w j) ∧ ∀ j < i, pairs z j = pairs w j

theorem retain_old {z : Events} (h : Retains i z w) (x : ℕ) (y : Bool) :
    Retains i ((x,y)::z) ((x,y)::w) := by
  constructor
  · intro j hj
    rw [rows_cons, rows_cons, h.1 j hj]
  · intro j hj
    rw [pairs_cons, pairs_cons, h.2 j hj]

theorem insert_row (i : ℕ) (s : Letters) (w : Events) (hw : Within (i+1) w)
    (eq : row left s = rows w i) :
    ∃ z, Within (i+2) z ∧ pairs z i = s ∧ Retains i z w := by
  induction s generalizing w with
  | nil =>
    refine ⟨w, fun x hx => Nat.lt_succ_of_lt (hw x hx), ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    induction w with
    | nil => rfl
    | cons x w ih =>
      obtain ⟨x,y⟩ := x
      obtain ⟨hx,h⟩ := within_cons.mp hw
      change x < i+1 at hx
      rw [rows_cons] at eq
      by_cases e : x = i
      · simp [e, row] at eq
      · rw [ite_eq_right e] at eq
        rw [pairs_cons, ite_eq_right e, ite_eq_right (by omega), ih h eq]
  | cons l s ih =>
    cases el : left l with
    | none =>
      rw [row, List.filterMap_cons, el] at eq
      obtain ⟨z,hz,p,r⟩ := ih w hw eq
      obtain ⟨y,ey⟩ : ∃ y : Bool, (if y then c else d) = l := by
        cases l <;> simp [left] at el
        · exact ⟨true,rfl⟩
        · exact ⟨false,rfl⟩
      refine ⟨(i+1,y)::z, within_cons.mpr ⟨by dsimp; omega,hz⟩, ?_, ?_, ?_⟩
      · simp [pairs_cons, ey, p]
      · intro j hj
        rw [rows_cons, ite_eq_right (by omega), r.1 j hj]
      · intro j hj
        rw [pairs_cons, ite_eq_right (by omega), ite_eq_right (by omega), r.2 j hj]
    | some y =>
      have ey : (if y then Letter.a else b) = l := by
        cases l <;> simp [left] at el <;> subst y <;> rfl
      rw [row, List.filterMap_cons, el] at eq
      change y :: row left s = rows w i at eq
      induction w with
      | nil => contradiction
      | cons x w recw =>
        obtain ⟨x,bx⟩ := x
        obtain ⟨hx,h⟩ := within_cons.mp hw
        change x < i+1 at hx
        rw [rows_cons] at eq
        by_cases e : x = i
        · subst x
          rw [ite_eq_left rfl, List.cons.injEq] at eq
          obtain ⟨rfl,eq⟩ := eq
          obtain ⟨z,hz,p,r⟩ := ih w h eq
          exact ⟨(i,y)::z, within_cons.mpr ⟨by dsimp; omega,hz⟩,
            by simp [pairs_cons, ey, p], retain_old r i y⟩
        · rw [ite_eq_right e] at eq
          obtain ⟨z,hz,p,r⟩ := recw h eq
          exact ⟨(x,bx)::z, within_cons.mpr ⟨by dsimp; omega,hz⟩,
            by rw [pairs_cons, ite_eq_right e, ite_eq_right (by omega), p], retain_old r x bx⟩

theorem simultaneous (D : ℕ) (u : Streams) (s : ℕ → Letters)
    (hs : ∀ i, i+1 < D → row left (s i) = u i ∧ row right (s i) = u (i+1)) :
    ∃ w, Within D w ∧ (∀ i < D, rows w i = u i) ∧ ∀ i, i+1 < D → pairs w i = s i := by
  induction D with
  | zero => exact ⟨[], by simp [Within], by simp, by simp⟩
  | succ D ih =>
    cases D with
    | zero =>
      refine ⟨(u 0).map (fun b => (0,b)), ?_, ?_, by simp⟩
      · intro x hx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        exact Nat.zero_lt_one
      · intro i hi
        obtain rfl : i = 0 := by omega
        induction u 0 with
        | nil => rfl
        | cons x l h => simp [rows_cons,h]
    | succ i =>
      obtain ⟨w,hw,r,p⟩ := ih (fun j hj => hs j (by omega))
      obtain ⟨l,q⟩ := hs i (by omega)
      obtain ⟨z,hz,e,k⟩ := insert_row i (s i) w hw (l.trans (r i (by omega)).symm)
      refine ⟨z,hz,?_,?_⟩
      · intro j hj
        by_cases a : j = i+1
        · subst j
          rw [← (pair_rows z i).2, e, q]
        · exact (k.1 j (by omega)).trans (r j (by omega))
      · intro j hj
        by_cases a : j = i
        · exact a.symm ▸ e
        · exact (k.2 j (by omega)).trans (p j (by omega))

end Growth1324.Forest.Strip
