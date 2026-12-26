import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part283
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part284

/-! Key piece 93 of 128, ranks 383629 to 384996. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_093_4 : joinScan keyJoint noMark 383629 [⟨0,86⟩] = some 539 := by
  rw [key_quick]
  decide +kernel

theorem key_093_5 : joinScan keyJoint noMark 384317 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_093_to_1 : joinScan keyJoint noMark 380901 [⟨0,171⟩] = some 973 :=
  (cut_octs 380901 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_093_0 key_093_1 rfl

theorem key_093_to_2 : joinScan keyJoint noMark 380901 [⟨0,256⟩] = some 1491 :=
  (cut_octs 380901 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_093_to_1 key_093_2 rfl

theorem key_093_to_3 : joinScan keyJoint noMark 380901 [⟨0,341⟩] = some 2009 :=
  (cut_octs 380901 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_093_to_2 key_093_3 rfl

theorem key_093_to_4 : joinScan keyJoint noMark 380901 [⟨0,427⟩] = some 2548 :=
  (cut_octs 380901 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_093_to_3 key_093_4 rfl

theorem key_093_to_5 : joinScan keyJoint noMark 380901 [⟨0,512⟩] = some 3073 :=
  (cut_octs 380901 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_093_to_4 key_093_5 rfl

/-- **Key piece 93,** the entry of the list `J7.pieces`. -/
theorem key_093 : PieceOK (pieceAt 93) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_093_to_5

end PriceKey
