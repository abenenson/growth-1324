import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part009
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part010

/-! Key piece 3 of 128, ranks 15007 to 16374. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_003_4 : joinScan keyJoint noMark 15007 [⟨0,86⟩] = some 434 := by
  rw [key_quick]
  decide +kernel

theorem key_003_5 : joinScan keyJoint noMark 15695 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_003_to_1 : joinScan keyJoint noMark 12279 [⟨0,171⟩] = some 1050 :=
  (cut_octs 12279 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_003_0 key_003_1 rfl

theorem key_003_to_2 : joinScan keyJoint noMark 12279 [⟨0,256⟩] = some 1631 :=
  (cut_octs 12279 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_003_to_1 key_003_2 rfl

theorem key_003_to_3 : joinScan keyJoint noMark 12279 [⟨0,341⟩] = some 2156 :=
  (cut_octs 12279 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_003_to_2 key_003_3 rfl

theorem key_003_to_4 : joinScan keyJoint noMark 12279 [⟨0,427⟩] = some 2590 :=
  (cut_octs 12279 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_003_to_3 key_003_4 rfl

theorem key_003_to_5 : joinScan keyJoint noMark 12279 [⟨0,512⟩] = some 3115 :=
  (cut_octs 12279 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_003_to_4 key_003_5 rfl

/-- **Key piece 3,** the entry of the list `J7.pieces`. -/
theorem key_003 : PieceOK (pieceAt 3) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_003_to_5

end PriceKey
