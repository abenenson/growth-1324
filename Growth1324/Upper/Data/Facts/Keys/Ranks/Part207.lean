import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part205
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part206

/-! Key piece 67 of 128, ranks 277139 to 278506. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_067_4 : joinScan keyJoint noMark 277139 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_067_5 : joinScan keyJoint noMark 277827 [⟨0,85⟩] = some 329 := by
  rw [key_quick]
  decide +kernel

theorem key_067_to_1 : joinScan keyJoint noMark 274411 [⟨0,171⟩] = some 847 :=
  (cut_octs 274411 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_067_0 key_067_1 rfl

theorem key_067_to_2 : joinScan keyJoint noMark 274411 [⟨0,256⟩] = some 1372 :=
  (cut_octs 274411 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_067_to_1 key_067_2 rfl

theorem key_067_to_3 : joinScan keyJoint noMark 274411 [⟨0,341⟩] = some 1890 :=
  (cut_octs 274411 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_067_to_2 key_067_3 rfl

theorem key_067_to_4 : joinScan keyJoint noMark 274411 [⟨0,427⟩] = some 2415 :=
  (cut_octs 274411 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_067_to_3 key_067_4 rfl

theorem key_067_to_5 : joinScan keyJoint noMark 274411 [⟨0,512⟩] = some 2744 :=
  (cut_octs 274411 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_067_to_4 key_067_5 rfl

/-- **Key piece 67,** the entry of the list `J7.pieces`. -/
theorem key_067 : PieceOK (pieceAt 67) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_067_to_5

end PriceKey
