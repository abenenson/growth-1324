import Growth1324.Upper.Check.Production.IntegerTables
import Growth1324.Upper.Check.Keys.Production.Store.AnyStore
import Growth1324.Upper.Check.Keys.Production.Fields.MissingWords
import Growth1324.Upper.Check.Keys.Production.Starts.SeedField

/-! The fields `keys` and `seed` of `PacketJoin.Checks X c`, for all tables `X`, so also for the tables
`real Y`. Only `joint` and `bank` of `PacketJoin.Tables` enter. Whatever else is needed is a premise. -/
namespace PriceKey
open Assembly Sharded Graph Graph.Binding Graph.Binding.KeyPack Word22

/-- The packet's store is the store of `Growth1324.Upper.Check.Keys.Production.Store.ComputedRows` on the packet's own files. -/
theorem joint_whole (X : PacketJoin.Tables) :
    PacketJoin.joint X = whole X.one X.oct X.files.edge X.owner := rfl

variable {X : PacketJoin.Tables}

/-! ### Keys -/

/-- **The field `keys`,** word for word. -/
theorem keys_field (s : ScansOf (PacketJoin.joint X) (Decode.labcAt X.files)) :
    ∀ j, j < 128 → shardOK (keyOK (PacketJoin.bank X).graph) j = true :=
  keys_store s

/-- One refused rank refuses the field. -/
theorem keys_refused {i : Nat} (hi : i < 520198) (no : keyOK (PacketJoin.bank X).graph i = false) :
    ¬ ∀ j, j < 128 → shardOK (keyOK (PacketJoin.bank X).graph) j = true := by
  intro h
  obtain ⟨j,hj,l,u⟩ := cover hi
  have t := shard_refused l u no
  rw [h j hj] at t
  cases t

/-- **A missing bare word refuses `keys`,** at any bare rank. -/
theorem keys_need_one {i : Nat} (hi : i < 520198) (bare : (operands i).saved = [])
    (gone : X.one.get (2^193-1) 19 i = 2^193-1) :
    ¬ ∀ j, j < 128 → shardOK (keyOK (PacketJoin.bank X).graph) j = true :=
  keys_refused hi (one_absent (B := X.oct) (E := X.files.edge) (O := X.owner) bare gone)

/-- **A missing octet word refuses `keys`,** at any rank of an octet. -/
theorem keys_need_oct {i r : Nat} {y : Forest} {st : Stack} (hi : i < 520198)
    (saved : (operands i).saved = (y,r)::st) (hr : r < 8)
    (gone : X.oct.get (2^312-1) 19 (i-r) = 2^312-1) :
    ¬ ∀ j, j < 128 → shardOK (keyOK (PacketJoin.bank X).graph) j = true :=
  keys_refused hi (oct_absent (A := X.one) (E := X.files.edge) (O := X.owner) saved hr gone)

/-! ### Payment starts -/

/-- **The field `seed`,** word for word: all six windows. The packet holds the bare words of
`J7.one`, and the row masks are the copied masks, which the scans of all key pieces supply. -/
theorem seed_field (one : Under 19 J7.one X.one) (cp : Copied (PacketJoin.joint X)) :
    ∀ j, j < 6 → window (fun i => PayShard.seedAt (PacketJoin.bank X).graph (PacketJoin.bank X).plan
      (PayShard.code i)) j = true :=
  seed_family (B := X.oct) (E := X.files.edge) (O := X.owner) one cp (Decode.labcAt X.files)

/-- Both fields from the scans and the bare words. -/
theorem both_fields (one : Under 19 J7.one X.one)
    (s : ScansOf (PacketJoin.joint X) (Decode.labcAt X.files)) :
    (∀ j, j < 128 → shardOK (keyOK (PacketJoin.bank X).graph) j = true) ∧
    ∀ j, j < 6 → window (fun i => PayShard.seedAt (PacketJoin.bank X).graph (PacketJoin.bank X).plan
      (PayShard.code i)) j = true :=
  ⟨keys_field s,seed_field one (small_store s).2⟩

end PriceKey
