import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part166
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part167

/-! Key piece 54 of 128, ranks 223891 to 225258. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_054_4 : joinScan keyJoint noMark 223891 [⟨0,86⟩] = some 434 := by
  rw [key_quick]
  decide +kernel

theorem key_054_5 : joinScan keyJoint noMark 224579 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_054_to_1 : joinScan keyJoint noMark 221163 [⟨0,171⟩] = some 952 :=
  (cut_octs 221163 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_054_0 key_054_1 rfl

theorem key_054_to_2 : joinScan keyJoint noMark 221163 [⟨0,256⟩] = some 1372 :=
  (cut_octs 221163 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_054_to_1 key_054_2 rfl

theorem key_054_to_3 : joinScan keyJoint noMark 221163 [⟨0,341⟩] = some 1890 :=
  (cut_octs 221163 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_054_to_2 key_054_3 rfl

theorem key_054_to_4 : joinScan keyJoint noMark 221163 [⟨0,427⟩] = some 2324 :=
  (cut_octs 221163 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_054_to_3 key_054_4 rfl

theorem key_054_to_5 : joinScan keyJoint noMark 221163 [⟨0,512⟩] = some 2744 :=
  (cut_octs 221163 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_054_to_4 key_054_5 rfl

/-- **Key piece 54,** the entry of the list `J7.pieces`. -/
theorem key_054 : PieceOK (pieceAt 54) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_054_to_5

end PriceKey
