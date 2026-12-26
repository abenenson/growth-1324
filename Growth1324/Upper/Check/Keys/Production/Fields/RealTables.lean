import Growth1324.Upper.Check.Keys.Production.Fields.KeysAndStarts
import Growth1324.Upper.Check.Keys.Production.Fields.FinalJoin

/-! The fields `keys` and `seed` of `PacketJoin.Checks (real Y) c`. What is left is where the stored
key words and the shared records stand in `Y`. Presence of the whole packet is another statement. -/
namespace PriceKey
open PacketJoin (Tables Trees real Checks)

variable {Y : Tables} {c : Bool → ℕ → TierWalk.Cursor}

/-- The first and the second premise are those of `PacketJoin.Missing.files`. -/
theorem real_placed (T : Trees) (files : (real Y).files = T.files) (owner : Y.owner = T.owners)
    (edges : T.edge = Growth1324.Upper.Data.Decode.Edges.tree)
    (owners : T.owner = Growth1324.Upper.Data.Decode.Owners.tree)
    (one : Under 19 J7.one Y.one) (oct : Under 19 J7.oct Y.oct) : Placed (real Y) where
  one := one
  oct := oct
  edge := by
    rw [files]
    change PacketJoin.fileOf 392348 256 11 T.edge = _
    rw [edges]
    rfl
  owner := by
    change Y.owner = _
    rw [owner]
    change PacketJoin.fileOf 392348 2048 8 T.owner = _
    rw [owners]
    rfl

theorem supplied (h : Placed (real Y)) : Supplied Y := ⟨h.one,key_scans h⟩

/-- **Both fields of the list of checks, filled.** The other fields come from `k`. -/
theorem real_checks (h : Placed (real Y)) (k : Checks (real Y) c) : Checks (real Y) c :=
  supplied_checks (supplied h) k

end PriceKey
