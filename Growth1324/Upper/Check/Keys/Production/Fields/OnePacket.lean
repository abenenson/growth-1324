import Growth1324.Upper.Check.Keys.Production.Fields.RealTables
import Growth1324.Upper.Check.Production.Join.PacketTables

/-! The fields `keys` and `seed` for the one real packet. `RealTables.Y` names every table once,
so nothing is a premise here. Presence of the packet is another statement and does not follow. -/
namespace PriceKey
open Assembly Sharded Graph Graph.Binding Graph.Binding.KeyPack
open PacketJoin (real bank Checks)
open RealTables (Y T)

/-- The key words, the edge records and the owners stand in the common packet. -/
theorem common_placed : Placed (real Y) :=
  real_placed T RealTables.real_files RealTables.owner_eq RealTables.edge_tree RealTables.owner_tree
    (by rw [RealTables.one_eq]; exact .same 19 J7.one)
    (by rw [RealTables.oct_eq]; exact .same 19 J7.oct)

/-- The argument of the first term. -/
theorem common_supplied : Supplied Y := supplied common_placed

/-- **The field `keys` of the common packet.** -/
theorem common_keys : ∀ j, j < 128 → shardOK (keyOK (bank (real Y)).graph) j = true :=
  keys_checked common_placed

/-- **The field `seed` of the common packet.** -/
theorem common_seed : ∀ j, j < 6 → window (fun i => PayShard.seedAt (bank (real Y)).graph
    (bank (real Y)).plan (PayShard.code i)) j = true :=
  seed_checked common_placed

/-- The two statements are the field types. This elaborates only if they are. -/
theorem common_checks {c : Bool → ℕ → TierWalk.Cursor} (k : Checks (real Y) c) :
    Checks (real Y) c :=
  { k with
    keys := common_keys
    seed := common_seed }

end PriceKey
