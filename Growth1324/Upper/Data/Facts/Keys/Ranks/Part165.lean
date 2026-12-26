import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part163
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part164

/-! Key piece 53 of 128, ranks 219795 to 221162. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_053_4 : joinScan keyJoint noMark 219795 [⟨0,86⟩] = some 434 := by
  rw [key_quick]
  decide +kernel

theorem key_053_5 : joinScan keyJoint noMark 220483 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_053_to_1 : joinScan keyJoint noMark 217067 [⟨0,171⟩] = some 952 :=
  (cut_octs 217067 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_053_0 key_053_1 rfl

theorem key_053_to_2 : joinScan keyJoint noMark 217067 [⟨0,256⟩] = some 1372 :=
  (cut_octs 217067 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_053_to_1 key_053_2 rfl

theorem key_053_to_3 : joinScan keyJoint noMark 217067 [⟨0,341⟩] = some 1890 :=
  (cut_octs 217067 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_053_to_2 key_053_3 rfl

theorem key_053_to_4 : joinScan keyJoint noMark 217067 [⟨0,427⟩] = some 2324 :=
  (cut_octs 217067 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_053_to_3 key_053_4 rfl

theorem key_053_to_5 : joinScan keyJoint noMark 217067 [⟨0,512⟩] = some 2744 :=
  (cut_octs 217067 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_053_to_4 key_053_5 rfl

/-- **Key piece 53,** the entry of the list `J7.pieces`. -/
theorem key_053 : PieceOK (pieceAt 53) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_053_to_5

end PriceKey
