import Growth1324.Upper.Check.Production.RealTables
import Growth1324.Upper.Check.Rows.Copies.Shared.TierTests
import Growth1324.Upper.Check.Rows.Copies.Shared.LayoutReady
import Growth1324.Upper.Check.Rows.Copies.Shared.LabelMarks
import Growth1324.Upper.Check.Rows.Copies.Shared.OneWindow
import Growth1324.Upper.Check.Rows.Copies.Shared.AllWindows

/-! The four fields `sides`, `copy`, `destinations` and `labels` of `Checks (real Y) c`.

`sides` and `copy` hold for every `Y`. The other two need that the record files of `Y` agree with
the records that were read: `CopyFiles` and `LabelFiles`. Neither says that a file is `Present`. -/
namespace SharedRead
open PacketJoin
open TierWalk (Cursor)

/-- The files of `X` have the listed chunks of all 96 copy windows. -/
structure CopyFiles (X : Tables) : Prop where
  window : ∀ j, j < 96 → Decode.Shares X.files (Family.fileAt j) (Family.partAt j)

/-- The files of `X` have the four chunks of label marks. -/
def LabelFiles (X : Tables) : Prop := Decode.Shares X.files records markParts

/-- **The field `destinations`** of `Checks X c`. -/
theorem destinations {X : Tables} (h : X.files.maps = mapsFile) (g : CopyFiles X) :
    ∀ j, j < 96 → Sharded.window (bank X).destination j = true :=
  fun j hj => window_ok h (g.window j hj) hj (Family.good_at j hj)

theorem real_sides (Y : Tables) :
    ∀ t, (PacketJoin.side (real Y) t).check (basis (real Y) t) (policy t) = true := sides rfl

theorem real_copy (Y : Tables) : CopyZ.ready (copyLayout (real Y)) = true := copy rfl

theorem real_destinations (Y : Tables) (g : CopyFiles (real Y)) :
    ∀ j, j < 96 → Sharded.window (bank (real Y)).destination j = true := destinations rfl g

theorem real_labels (Y : Tables) (g : LabelFiles (real Y)) :
    ∀ j, j < 2 → Sharded.window (bank (real Y)).tag j = true := labels g

/-- The wording is that of `Checks`: with all other fields as given, these four complete it. -/
theorem complete {Y : Tables} {c : Bool → ℕ → Cursor} (g : CopyFiles (real Y))
    (m : LabelFiles (real Y)) (k : ((∀ t, (PacketJoin.side (real Y) t).check (basis (real Y) t)
        (policy t) = true) → CopyZ.ready (copyLayout (real Y)) = true →
      (∀ j, j < 96 → Sharded.window (bank (real Y)).destination j = true) →
      (∀ j, j < 2 → Sharded.window (bank (real Y)).tag j = true) → Checks (real Y) c)) :
    Checks (real Y) c :=
  k (real_sides Y) (real_copy Y) (real_destinations Y g) (real_labels Y m)

/-- And each field of `Checks` has exactly these types. -/
theorem same_fields {Y : Tables} {c : Bool → ℕ → Cursor} (k : Checks (real Y) c) :
    (∀ t, (PacketJoin.side (real Y) t).check (basis (real Y) t) (policy t) = true) ∧
      CopyZ.ready (copyLayout (real Y)) = true ∧
      (∀ j, j < 96 → Sharded.window (bank (real Y)).destination j = true) ∧
      ∀ j, j < 2 → Sharded.window (bank (real Y)).tag j = true :=
  ⟨k.sides,k.copy,k.destinations,k.labels⟩

end SharedRead
