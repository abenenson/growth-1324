import Growth1324.Upper.Data.Facts.Copies.LabelMarks
import Growth1324.Upper.Check.Production.IntegerTables
import Growth1324.Upper.Check.Rows.Dense.PackedStoreTest

/-! No label is marked, so both label windows hold with nothing compared. The bank has no
label copies at all: a marked label would be refused. -/
namespace SharedRead
open Assembly P9Leaf PacketJoin

variable {X : Tables}

theorem unmarked_labels (g : Decode.Shares X.files records markParts) {l : ℕ} (hl : l < 6919) :
    Decode.labcAt X.files l = false := by
  have q := each_iff.mp SharedChecks.marks_quiet l hl
  beta_reduce at q
  rw [show Nat.add 0 l = l from Nat.zero_add l, Bool.and_eq_true] at q
  have e : Decode.labcAt X.files l = Decode.labcAt records l :=
    congrArg (fun w => Nat.beq (field 32 w 0) 1)
      (Decode.get_same (i := 7) g q.1 Decode.indexBytes)
  rw [e]
  cases z : Decode.labcAt records l with
  | false => rfl
  | true =>
    rw [z] at q
    exact absurd q.2 Bool.false_ne_true

/-- **The windows are empty:** no label is marked. -/
theorem no_marks (g : Decode.Shares X.files records markParts) (l : Fin 6919) :
    ¬ CopyZ.marked (bank X).plan l := fun m =>
  Bool.false_ne_true ((unmarked_labels g l.isLt).symm.trans m.2.2)

/-- **The field `labels`** of `Checks X c`. -/
theorem labels (g : Decode.Shares X.files records markParts) :
    ∀ j, j < 2 → Sharded.window (bank X).tag j = true := by
  intro j hj
  refine (Sharded.window_iff _).mpr ⟨by unfold Graph.Binding.Mask.start; omega, fun l _ => ?_⟩
  exact ite_eq_right (no_marks g l)

/-- A marked label is refused by the bank, since it holds no label copy. -/
theorem marked_refused {l : Fin 6919} (m : CopyZ.marked (bank X).plan l) :
    (bank X).tag l = false := by
  refine (ite_eq_left m).trans ?_
  change (_ && false) = false
  rw [Bool.and_false]

end SharedRead
