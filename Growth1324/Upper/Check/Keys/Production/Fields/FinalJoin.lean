import Growth1324.Upper.Check.Production.RealTables
import Growth1324.Upper.Check.Keys.Production.Fields.AnyTables

/-! The fields `keys` and `seed` of `PacketJoin.Checks (real Y) c`, from the scans and the bare words. -/
namespace PriceKey
open PacketJoin (Tables real joint Checks)

variable {Y : Tables} {c : Bool → ℕ → TierWalk.Cursor}

/-- What the two fields need, in terms of `Y`: the bare words of `J7.one` and the scans of all 128
key pieces. -/
structure Supplied (Y : Tables) : Prop where
  one : Under 19 J7.one Y.one
  scans : ScansOf (joint (real Y)) (Decode.labcAt (real Y).files)

/-- Both fields of the list of checks can be filled from `Supplied`. This elaborates only if the two
statements are the field types. -/
theorem supplied_checks (s : Supplied Y) (k : Checks (real Y) c) : Checks (real Y) c :=
  { k with
    keys := keys_field s.scans
    seed := seed_field s.one (small_store s.scans).2 }

end PriceKey
