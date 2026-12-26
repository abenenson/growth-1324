import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part169
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part170

/-! Key piece 55 of 128, ranks 227987 to 229354. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_055_4 : joinScan keyJoint noMark 227987 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_055_5 : joinScan keyJoint noMark 228675 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_055_to_1 : joinScan keyJoint noMark 225259 [⟨0,171⟩] = some 1050 :=
  (cut_octs 225259 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_055_0 key_055_1 rfl

theorem key_055_to_2 : joinScan keyJoint noMark 225259 [⟨0,256⟩] = some 1568 :=
  (cut_octs 225259 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_055_to_1 key_055_2 rfl

theorem key_055_to_3 : joinScan keyJoint noMark 225259 [⟨0,341⟩] = some 1841 :=
  (cut_octs 225259 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_055_to_2 key_055_3 rfl

theorem key_055_to_4 : joinScan keyJoint noMark 225259 [⟨0,427⟩] = some 2373 :=
  (cut_octs 225259 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_055_to_3 key_055_4 rfl

theorem key_055_to_5 : joinScan keyJoint noMark 225259 [⟨0,512⟩] = some 2891 :=
  (cut_octs 225259 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_055_to_4 key_055_5 rfl

/-- **Key piece 55,** the entry of the list `J7.pieces`. -/
theorem key_055 : PieceOK (pieceAt 55) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_055_to_5

end PriceKey
