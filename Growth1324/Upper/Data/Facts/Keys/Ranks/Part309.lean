import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part307
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part308

/-! Key piece 101 of 128, ranks 416395 to 417762. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_101_4 : joinScan keyJoint noMark 416395 [⟨0,86⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_101_5 : joinScan keyJoint noMark 417083 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_101_to_1 : joinScan keyJoint noMark 413667 [⟨0,171⟩] = some 1008 :=
  (cut_octs 413667 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_101_0 key_101_1 rfl

theorem key_101_to_2 : joinScan keyJoint noMark 413667 [⟨0,256⟩] = some 1337 :=
  (cut_octs 413667 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_101_to_1 key_101_2 rfl

theorem key_101_to_3 : joinScan keyJoint noMark 413667 [⟨0,341⟩] = some 1862 :=
  (cut_octs 413667 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_101_to_2 key_101_3 rfl

theorem key_101_to_4 : joinScan keyJoint noMark 413667 [⟨0,427⟩] = some 2380 :=
  (cut_octs 413667 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_101_to_3 key_101_4 rfl

theorem key_101_to_5 : joinScan keyJoint noMark 413667 [⟨0,512⟩] = some 2905 :=
  (cut_octs 413667 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_101_to_4 key_101_5 rfl

/-- **Key piece 101,** the entry of the list `J7.pieces`. -/
theorem key_101 : PieceOK (pieceAt 101) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_101_to_5

end PriceKey
