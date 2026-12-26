import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part301
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part302

/-! Key piece 99 of 128, ranks 408203 to 409570. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_099_4 : joinScan keyJoint noMark 408203 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_099_5 : joinScan keyJoint noMark 408891 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_099_to_1 : joinScan keyJoint noMark 405475 [⟨0,171⟩] = some 1043 :=
  (cut_octs 405475 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_099_0 key_099_1 rfl

theorem key_099_to_2 : joinScan keyJoint noMark 405475 [⟨0,256⟩] = some 1568 :=
  (cut_octs 405475 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_099_to_1 key_099_2 rfl

theorem key_099_to_3 : joinScan keyJoint noMark 405475 [⟨0,341⟩] = some 2086 :=
  (cut_octs 405475 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_099_to_2 key_099_3 rfl

theorem key_099_to_4 : joinScan keyJoint noMark 405475 [⟨0,427⟩] = some 2611 :=
  (cut_octs 405475 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_099_to_3 key_099_4 rfl

theorem key_099_to_5 : joinScan keyJoint noMark 405475 [⟨0,512⟩] = some 3136 :=
  (cut_octs 405475 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_099_to_4 key_099_5 rfl

/-- **Key piece 99,** the entry of the list `J7.pieces`. -/
theorem key_099 : PieceOK (pieceAt 99) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_099_to_5

end PriceKey
