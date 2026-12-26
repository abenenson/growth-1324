import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part316
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part317

/-! Key piece 104 of 128, ranks 428683 to 430050. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_104_4 : joinScan keyJoint noMark 428683 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_104_5 : joinScan keyJoint noMark 429371 [⟨0,85⟩] = some 301 := by
  rw [key_quick]
  decide +kernel

theorem key_104_to_1 : joinScan keyJoint noMark 425955 [⟨0,171⟩] = some 1001 :=
  (cut_octs 425955 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_104_0 key_104_1 rfl

theorem key_104_to_2 : joinScan keyJoint noMark 425955 [⟨0,256⟩] = some 1547 :=
  (cut_octs 425955 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_104_to_1 key_104_2 rfl

theorem key_104_to_3 : joinScan keyJoint noMark 425955 [⟨0,341⟩] = some 2093 :=
  (cut_octs 425955 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_104_to_2 key_104_3 rfl

theorem key_104_to_4 : joinScan keyJoint noMark 425955 [⟨0,427⟩] = some 2695 :=
  (cut_octs 425955 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_104_to_3 key_104_4 rfl

theorem key_104_to_5 : joinScan keyJoint noMark 425955 [⟨0,512⟩] = some 2996 :=
  (cut_octs 425955 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_104_to_4 key_104_5 rfl

/-- **Key piece 104,** the entry of the list `J7.pieces`. -/
theorem key_104 : PieceOK (pieceAt 104) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_104_to_5

end PriceKey
