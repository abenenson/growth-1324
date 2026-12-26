import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part229
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part230

/-! Key piece 75 of 128, ranks 309907 to 311274. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_075_4 : joinScan keyJoint noMark 309907 [⟨0,86⟩] = some 56 := by
  rw [key_quick]
  decide +kernel

theorem key_075_5 : joinScan keyJoint noMark 310595 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_075_to_1 : joinScan keyJoint noMark 307179 [⟨0,171⟩] = some 1057 :=
  (cut_octs 307179 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_075_0 key_075_1 rfl

theorem key_075_to_2 : joinScan keyJoint noMark 307179 [⟨0,256⟩] = some 1568 :=
  (cut_octs 307179 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_075_to_1 key_075_2 rfl

theorem key_075_to_3 : joinScan keyJoint noMark 307179 [⟨0,341⟩] = some 2058 :=
  (cut_octs 307179 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_075_to_2 key_075_3 rfl

theorem key_075_to_4 : joinScan keyJoint noMark 307179 [⟨0,427⟩] = some 2114 :=
  (cut_octs 307179 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_075_to_3 key_075_4 rfl

theorem key_075_to_5 : joinScan keyJoint noMark 307179 [⟨0,512⟩] = some 2639 :=
  (cut_octs 307179 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_075_to_4 key_075_5 rfl

/-- **Key piece 75,** the entry of the list `J7.pieces`. -/
theorem key_075 : PieceOK (pieceAt 75) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_075_to_5

end PriceKey
