import Growth1324.Upper.Check.Keys.Production.Scans.AllPieces
import Growth1324.Upper.Check.Keys.Production.Fields.AnyTables

/-! The fields `keys` and `seed` for every packet that holds the stored key words and the shared
edge and owner records. No scan is a premise. -/
namespace PriceKey
open Assembly Sharded Graph Graph.Binding Graph.Binding.KeyPack Word22
open Tile (extent)

/-- Where the tables have to stand in the packet. Other records of the packet do not matter here. -/
structure Placed (X : PacketJoin.Tables) : Prop where
  one : Under 19 J7.one X.one
  oct : Under 19 J7.oct X.oct
  edge : X.files.edge = Growth1324.Upper.Data.Decode.Edges.file
  owner : X.owner = Growth1324.Upper.Data.Decode.Owners.file

theorem heads_same {E F : Decode.File} (e : F = E) (c : Nat) : Heads E F c := by
  subst e
  exact ⟨rfl,rfl,fun _ _ => rfl⟩

theorem pieces_fit : ∀ y, y ∈ J7.pieces → y.start + extent y.plan ≤ 520198 := by
  have t : (J7.pieces.all fun y => Nat.ble (Nat.add y.start (extent y.plan)) 520198) = true := by
    decide +kernel
  exact fun y hy => Nat.le_of_ble_eq_true (List.all_eq_true.mp t y hy)

/-- **Every word that a key reads is a record:** its source word, its row word and its target. -/
theorem words_present : ∀ i, i < 520198 → Reads keyJoint i :=
  fun i hi => reads hi (law_store (lab := noMark) scans_all i hi)

variable {X : PacketJoin.Tables}

theorem key_sub (h : Placed X) : Sub keyJoint (PacketJoin.joint X) :=
  partly_sub h.one h.oct (heads_same h.edge 1533) (heads_same h.owner 192)
    (by decide +kernel) (by decide +kernel)

/-- All 128 pieces over the packet's computed row words, with the packet's own label test. -/
theorem key_scans (h : Placed X) : ScansOf (PacketJoin.joint X) (Decode.labcAt X.files) :=
  fun y hy => scan_free (lab := noMark) (fun _ h => absurd h Bool.false_ne_true) (pieces_fit y hy)
    (scan_sub (key_sub h) (pieces_fit y hy) (scans_all y hy))

/-- **The field `keys`.** -/
theorem keys_checked (h : Placed X) :
    ∀ j, j < 128 → shardOK (keyOK (PacketJoin.bank X).graph) j = true :=
  keys_field (key_scans h)

/-- **The field `seed`.** The scans of the key pieces supply the copied masks. -/
theorem seed_checked (h : Placed X) :
    ∀ j, j < 6 → window (fun i => PayShard.seedAt (PacketJoin.bank X).graph (PacketJoin.bank X).plan
      (PayShard.code i)) j = true :=
  seed_field h.one (small_store (key_scans h)).2

end PriceKey
