import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part187
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part188

/-! Key piece 61 of 128, ranks 252563 to 253930. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_061_4 : joinScan keyJoint noMark 252563 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_061_5 : joinScan keyJoint noMark 253251 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_061_to_1 : joinScan keyJoint noMark 249835 [⟨0,171⟩] = some 1050 :=
  (cut_octs 249835 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_061_0 key_061_1 rfl

theorem key_061_to_2 : joinScan keyJoint noMark 249835 [⟨0,256⟩] = some 1568 :=
  (cut_octs 249835 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_061_to_1 key_061_2 rfl

theorem key_061_to_3 : joinScan keyJoint noMark 249835 [⟨0,341⟩] = some 2086 :=
  (cut_octs 249835 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_061_to_2 key_061_3 rfl

theorem key_061_to_4 : joinScan keyJoint noMark 249835 [⟨0,427⟩] = some 2618 :=
  (cut_octs 249835 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_061_to_3 key_061_4 rfl

theorem key_061_to_5 : joinScan keyJoint noMark 249835 [⟨0,512⟩] = some 3136 :=
  (cut_octs 249835 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_061_to_4 key_061_5 rfl

/-- **Key piece 61,** the entry of the list `J7.pieces`. -/
theorem key_061 : PieceOK (pieceAt 61) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_061_to_5

end PriceKey
