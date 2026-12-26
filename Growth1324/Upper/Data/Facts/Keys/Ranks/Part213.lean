import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part211
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part212

/-! Key piece 69 of 128, ranks 285331 to 286698. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_069_4 : joinScan keyJoint noMark 285331 [⟨0,86⟩] = some 35 := by
  rw [key_quick]
  decide +kernel

theorem key_069_5 : joinScan keyJoint noMark 286019 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_069_to_1 : joinScan keyJoint noMark 282603 [⟨0,171⟩] = some 1043 :=
  (cut_octs 282603 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_069_0 key_069_1 rfl

theorem key_069_to_2 : joinScan keyJoint noMark 282603 [⟨0,256⟩] = some 1568 :=
  (cut_octs 282603 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_069_to_1 key_069_2 rfl

theorem key_069_to_3 : joinScan keyJoint noMark 282603 [⟨0,341⟩] = some 2086 :=
  (cut_octs 282603 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_069_to_2 key_069_3 rfl

theorem key_069_to_4 : joinScan keyJoint noMark 282603 [⟨0,427⟩] = some 2121 :=
  (cut_octs 282603 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_069_to_3 key_069_4 rfl

theorem key_069_to_5 : joinScan keyJoint noMark 282603 [⟨0,512⟩] = some 2646 :=
  (cut_octs 282603 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_069_to_4 key_069_5 rfl

/-- **Key piece 69,** the entry of the list `J7.pieces`. -/
theorem key_069 : PieceOK (pieceAt 69) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_069_to_5

end PriceKey
