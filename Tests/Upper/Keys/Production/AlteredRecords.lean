import Growth1324.Upper.Check.Keys.Production.Fields.KeysAndStarts

/-! Altered shared records and missing key words, against the accepted pieces 0 and 94. Piece 94
is tested with edge chunk 387 cleared. -/
namespace PriceKey
open Graph Graph.Binding Graph.Binding.KeyPack Word22

/-- Chunk `k` of a file replaced by `f` of it. -/
noncomputable def changed (F : Decode.File) (k : Nat) (f : Nat → Nat) : Decode.File :=
  ⟨F.n,F.per,fun j => P9Leaf.force j fun j => cond (Nat.beq j k) (f (F.chunk j)) (F.chunk j)⟩

/-- The scan's store over altered files. -/
noncomputable def overFiles (E O : Decode.File) : Joint := partly J7.one J7.oct E O 392348

theorem over_same : overFiles Growth1324.Upper.Data.Decode.Edges.file
    Growth1324.Upper.Data.Decode.Owners.file = keyJoint := rfl

def planA : List Tile.Run := [⟨1,0⟩,⟨2,0⟩,⟨5,1⟩,⟨14,4⟩,⟨42,22⟩,⟨132,96⟩,⟨429,310⟩]

/-- A piece whose first rank is refused is refused. -/
theorem start_refused {J : Joint} (no : joinScan J noMark 0 [⟨1,0⟩] = none) :
    joinScan J noMark 0 planA = none :=
  (cut_append 0 [⟨1,0⟩] [⟨2,0⟩,⟨5,1⟩,⟨14,4⟩,⟨42,22⟩,⟨132,96⟩,⟨429,310⟩]).refuse_first
    (by decide +kernel) no

/-- Piece 94 begins with 330 octets. A refused first octet refuses it. -/
theorem octet_refused {J : Joint} (no : joinScan J noMark 384997 [⟨0,1⟩] = none) :
    joinScan J noMark 384997 [⟨0,330⟩,⟨1430,3⟩] = none :=
  (cut_octs 384997 [] 0 1 329 [⟨1430,3⟩]).refuse_first (by decide +kernel) no

/-- Code 0 of edge record 0 changed by one. -/
theorem code_changed : joinScan (overFiles (changed Growth1324.Upper.Data.Decode.Edges.file 0
    fun w => Nat.xor w (Nat.pow 2 96)) Growth1324.Upper.Data.Decode.Owners.file) noMark 0 planA =
      none := start_refused (by decide +kernel)

/-- One bit of the use mask of edge record 0 flipped. -/
theorem use_changed : joinScan (overFiles (changed Growth1324.Upper.Data.Decode.Edges.file 0
    fun w => Nat.xor w (Nat.pow 2 32)) Growth1324.Upper.Data.Decode.Owners.file) noMark 0 planA =
      none := start_refused (by decide +kernel)

/-- The owner of row 0 one too high: rank 0 owns no row any more, so the count falls. -/
theorem owner_changed : joinScan (overFiles Growth1324.Upper.Data.Decode.Edges.file
    (changed Growth1324.Upper.Data.Decode.Owners.file 0 fun w => Nat.add w 1)) noMark 0
      [⟨1,0⟩] = some 0 ∧ joinScan keyJoint noMark 0 [⟨1,0⟩] = some 1 := by
  decide +kernel

/-- With edge chunk 387 zeroed, the first octet of piece 94 fails. -/
theorem edge_absent : joinScan (overFiles (changed Growth1324.Upper.Data.Decode.Edges.file 387
    fun _ => 0) Growth1324.Upper.Data.Decode.Owners.file) noMark 384997 [⟨0,330⟩,⟨1430,3⟩] =
      none := octet_refused (by decide +kernel)

/-- The same octet passes over the unchanged files. -/
theorem octet_sound : (joinScan keyJoint noMark 384997 [⟨0,1⟩]).isSome = true := by
  decide +kernel

/-- An owner count one too high. -/
theorem count_changed : joinScan keyJoint noMark (pieceAt 94).start (pieceAt 94).plan ≠
    some ((pieceAt 94).own+1) := by
  have h : joinScan keyJoint noMark (pieceAt 94).start (pieceAt 94).plan = some (pieceAt 94).own :=
    key_094
  rw [h]
  intro e
  exact absurd (Option.some.inj e) (Nat.ne_of_lt (Nat.lt_succ_self _))

/-! ### Missing key words -/

/-- Shard 0 of `keys` without the bare words. -/
theorem ones_missing : shardOK (keyOK (tables (whole (.leaf 0) J7.oct
    Growth1324.Upper.Data.Decode.Edges.file Growth1324.Upper.Data.Decode.Owners.file).store)) 0 =
      false :=
  shard_refused (i := 0) (by decide) (by decide) (one_absent rfl rfl)

/-- Shard 0 of `keys` without the octet words. Rank 8 is the first lane of the first octet. -/
theorem octs_missing : shardOK (keyOK (tables (whole J7.one (.leaf 0)
    Growth1324.Upper.Data.Decode.Edges.file Growth1324.Upper.Data.Decode.Owners.file).store)) 0 =
      false :=
  shard_refused (i := 8) (by decide) (by decide) (by decide +kernel)

end PriceKey
