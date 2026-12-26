import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part038
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part039

/-! Key piece 12 of 128, ranks 51869 to 53236. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_012_4 : joinScan keyJoint noMark 51869 [⟨0,86⟩] = some 287 := by
  rw [key_quick]
  decide +kernel

theorem key_012_5 : joinScan keyJoint noMark 52557 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_012_to_1 : joinScan keyJoint noMark 49141 [⟨0,171⟩] = some 952 :=
  (cut_octs 49141 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_012_0 key_012_1 rfl

theorem key_012_to_2 : joinScan keyJoint noMark 49141 [⟨0,256⟩] = some 1470 :=
  (cut_octs 49141 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_012_to_1 key_012_2 rfl

theorem key_012_to_3 : joinScan keyJoint noMark 49141 [⟨0,341⟩] = some 1988 :=
  (cut_octs 49141 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_012_to_2 key_012_3 rfl

theorem key_012_to_4 : joinScan keyJoint noMark 49141 [⟨0,427⟩] = some 2275 :=
  (cut_octs 49141 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_012_to_3 key_012_4 rfl

theorem key_012_to_5 : joinScan keyJoint noMark 49141 [⟨0,512⟩] = some 2793 :=
  (cut_octs 49141 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_012_to_4 key_012_5 rfl

/-- **Key piece 12,** the entry of the list `J7.pieces`. -/
theorem key_012 : PieceOK (pieceAt 12) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_012_to_5

end PriceKey
