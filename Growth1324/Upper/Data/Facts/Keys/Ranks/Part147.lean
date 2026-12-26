import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part145
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part146

/-! Key piece 47 of 128, ranks 195219 to 196586. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_047_4 : joinScan keyJoint noMark 195219 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

theorem key_047_5 : joinScan keyJoint noMark 195907 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_047_to_1 : joinScan keyJoint noMark 192491 [⟨0,171⟩] = some 952 :=
  (cut_octs 192491 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_047_0 key_047_1 rfl

theorem key_047_to_2 : joinScan keyJoint noMark 192491 [⟨0,256⟩] = some 1372 :=
  (cut_octs 192491 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_047_to_1 key_047_2 rfl

theorem key_047_to_3 : joinScan keyJoint noMark 192491 [⟨0,341⟩] = some 1841 :=
  (cut_octs 192491 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_047_to_2 key_047_3 rfl

theorem key_047_to_4 : joinScan keyJoint noMark 192491 [⟨0,427⟩] = some 2324 :=
  (cut_octs 192491 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_047_to_3 key_047_4 rfl

theorem key_047_to_5 : joinScan keyJoint noMark 192491 [⟨0,512⟩] = some 2744 :=
  (cut_octs 192491 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_047_to_4 key_047_5 rfl

/-- **Key piece 47,** the entry of the list `J7.pieces`. -/
theorem key_047 : PieceOK (pieceAt 47) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_047_to_5

end PriceKey
