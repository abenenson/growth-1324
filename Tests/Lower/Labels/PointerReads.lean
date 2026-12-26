module

public import Growth1324.Lower.Finite.Labels.PointerReads
public import Tests.Lower.Labels.KeptRows

/-! # Controls for the label reader

The nine synthetic labels of `Tests.Lower.Labels.KeptRows`, read from their pointers. Lists with a pointer
that does not go back, an exchanged pair, a repeated label or a label of 32 vertices are refused by the walk.
The self-child, swapped, repeated and oversized examples also exhibit a failed premise. -/
@[expose] public section
namespace Domino.Motif.Bind.Rule.Test
open Finset Forest Checker Checker.Direct Checker.Direct.Cuts

/-! ## Nine labels -/

def left9 (i : ℕ) : ℕ := lefts.getD i 0
def kids9 (i : ℕ) : ℕ := kidss.getD i 0

/-- The reader gives the nine labels, the empty one first. -/
theorem nine_read : ∀ i ∈ range 9, labelAt left9 kids9 i = label i := by decide +kernel

/-- The computed keys are the ones that `Tests.Lower.Labels.KeptRows` stores. -/
theorem nine_computed : (List.range 9).map (keyAt left9 kids9) = nineKeys := by decide +kernel

theorem nine_climb : climb (keyAt left9 kids9) 8 0 = true := by decide +kernel

theorem nine_up : ∀ i, i+1 < 9 → keyAt left9 kids9 i < keyAt left9 kids9 (i+1) := fun i h ↦
  climb_sound nine_climb i (Nat.zero_le _) (by omega)

/-- The three premises in use: stored form, different labels, and the place of each label. -/
theorem nine_step {i : ℕ} (pos : 0 < i) (hi : i < 9) : labelAt left9 kids9 i =
    (labelAt left9 kids9 (left9 i)).join (.node (labelAt left9 kids9 (kids9 i)) .nil) :=
  labelAt_step (back_of_up nine_up) pos hi

theorem nine_apart {i j : ℕ} (hi : i < 9) (hj : j < 9) (e : labelAt left9 kids9 i = labelAt left9 kids9 j) :
    i = j := labelAt_inj nine_up hi hj e

theorem nine_found {i : ℕ} (hi : i < 9) :
    placeBy (keyTable left9 kids9 9 4) wide (labelAt left9 kids9 i) = some i :=
  placeBy_labelAt nine_up (by decide) (fun j _ ↦ widths_code (labelAt left9 kids9 j)) hi

theorem nine_rows {i : ℕ} (hi : i < 9) : four.slot i ≠ 0 ↔
    i = 0 ∨ ∃ j, 0 < j ∧ j < 9 ∧ promote (labelAt left9 kids9 j) = labelAt left9 kids9 i :=
  four_law.image (t := four) (label := labelAt left9 kids9) (fun _ a _ b e ↦ nine_apart a b e)
    (fun _ pos lt ↦ KeptIndex.promote_drop (t := four) (left := left9) (kids := kids9) labelAt_zero
      (fun _ p l ↦ nine_step p l) nine_links pos lt) hi

/-- `leaves 4` and `tower 4` have no place. The digit guard refuses `(0,34)`, which has the raw key of `12`. -/
theorem nine_outside : placeBy (keyTable left9 kids9 9 4) wide (leaves 4) = none ∧
    placeBy (keyTable left9 kids9 9 4) wide (tower 4) = none ∧
    (keyTable left9 kids9 9 4).find [0,34] = none ∧ (keyTable left9 kids9 9 4).find [1,2] = some 3 ∧
    rawKey [0,34] = keyAt left9 kids9 3 := by decide +kernel

/-! ## Damaged pointers -/

/-- The list with one pointer replaced. -/
def put (f : ℕ → ℕ) (at' new i : ℕ) : ℕ := if i = at' then new else f i

/-- A label that is its own child, one whose first part is itself, and one that points ahead. -/
theorem cycle_refused :
    keyAt left9 (put kids9 4 4) 4 = 0 ∧ climb (keyAt left9 (put kids9 4 4)) 8 0 = false ∧
    keyAt (put left9 6 6) kids9 6 = 0 ∧ climb (keyAt (put left9 6 6) kids9) 8 0 = false ∧
    keyAt left9 (put kids9 4 7) 4 = 0 ∧ climb (keyAt left9 (put kids9 4 7)) 8 0 = false := by decide +kernel

/-- With label 0 empty, label 4 cannot have left part 0 and be its own child. -/
theorem cycle_false (label : ℕ → Forest) (h : label 4 = (label 0).join (.node (label 4) .nil))
    (zero : label 0 = .nil) : False := by
  have n := congrArg nodes h
  simp only [zero,join,nodes] at n
  omega

/-- The labels `02` and `12` exchanged with each other. Both are still valid labels. -/
theorem order_refused :
    climb (keyAt (put (put left9 2 1) 3 0) (put (put kids9 2 0) 3 1)) 8 0 = false ∧
    labelAt (put (put left9 2 1) 3 0) (put (put kids9 2 0) 3 1) 2 = label 3 ∧
    labelAt (put (put left9 2 1) 3 0) (put (put kids9 2 0) 3 1) 3 = label 2 := by decide +kernel

/-- After the exchange, bisection fails to return the original index for at least one query. -/
theorem order_needed : ¬∀ i < 9, placeBy (keyTable (put (put left9 2 1) 3 0) (put (put kids9 2 0) 3 1) 9 4) wide
    (labelAt (put (put left9 2 1) 3 0) (put (put kids9 2 0) 3 1) i) = some i := by decide +kernel

/-- The label `12` stored a second time in place of `003`. -/
theorem repeat_refused : climb (keyAt (put left9 4 1) (put kids9 4 0)) 8 0 = false ∧
    labelAt (put left9 4 1) (put kids9 4 0) 3 = labelAt (put left9 4 1) (put kids9 4 0) 4 := by decide +kernel

/-! ## The guard on the digits -/

/-- Label `i` is the forest of `i` leaves. -/
def before (i : ℕ) : ℕ := i-1
def none' (_ : ℕ) : ℕ := 0

/-- 31 vertices are accepted. The next label has the digit 32 and no key. -/
theorem digit_refused : climb (keyAt before none') 31 0 = true ∧ climb (keyAt before none') 32 0 = false ∧
    keyAt before none' 32 = 0 ∧ codeKey (widths (labelAt before none' 31)) = some (keyAt before none' 31) ∧
    codeKey (widths (labelAt before none' 32)) = none := by decide +kernel

/-- For 32 vertices no key table can meet the premise of `placeBy_label`. -/
theorem digit_false (key : ℕ → ℕ) : codeKey (widths (labelAt before none' 32)) ≠ some (key 32) := by
  rw [digit_refused.2.2.2.2]
  exact fun h ↦ nomatch h

/-! ## Damaged tables -/

/-- The high and low keys break lookup. Exchanging keys 5 and 6 breaks the increasing order. -/
theorem table_refused :
    codeKey (widths (label 3)) ≠ some (put (keyAt left9 kids9) 3 1059 3) ∧
    codeKey (widths (label 3)) ≠ some (put (keyAt left9 kids9) 3 1057 3) ∧
    placeBy ⟨9,4,put (keyAt left9 kids9) 3 1059,id⟩ wide (label 3) = none ∧
    placeBy ⟨9,4,put (keyAt left9 kids9) 3 1057,id⟩ wide (label 3) = none ∧
    climb (put (put (keyAt left9 kids9) 5 32835) 6 32803) 8 0 = false := by decide +kernel

/-- A table that is one place short does not find the last label. -/
theorem short_refused : placeBy (keyTable left9 kids9 8 4) wide (label 8) = none ∧
    placeBy (keyTable left9 kids9 9 3) wide (label 8) = none := by decide +kernel

end Domino.Motif.Bind.Rule.Test
