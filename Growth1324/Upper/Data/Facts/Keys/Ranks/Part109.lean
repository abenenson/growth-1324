import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part107
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part108

/-! Key piece 35 of 128, ranks 146069 to 147436. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_035_4 : joinScan keyJoint noMark 146069 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_035_5 : joinScan keyJoint noMark 146757 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_035_to_1 : joinScan keyJoint noMark 143341 [⟨0,171⟩] = some 1120 :=
  (cut_octs 143341 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_035_0 key_035_1 rfl

theorem key_035_to_2 : joinScan keyJoint noMark 143341 [⟨0,256⟩] = some 1372 :=
  (cut_octs 143341 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_035_to_1 key_035_2 rfl

theorem key_035_to_3 : joinScan keyJoint noMark 143341 [⟨0,341⟩] = some 1890 :=
  (cut_octs 143341 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_035_to_2 key_035_3 rfl

theorem key_035_to_4 : joinScan keyJoint noMark 143341 [⟨0,427⟩] = some 2422 :=
  (cut_octs 143341 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_035_to_3 key_035_4 rfl

theorem key_035_to_5 : joinScan keyJoint noMark 143341 [⟨0,512⟩] = some 2947 :=
  (cut_octs 143341 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_035_to_4 key_035_5 rfl

/-- **Key piece 35,** the entry of the list `J7.pieces`. -/
theorem key_035 : PieceOK (pieceAt 35) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_035_to_5

end PriceKey
