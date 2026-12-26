import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part006
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part007

/-! Key piece 2 of 128, ranks 10911 to 12278. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_002_4 : joinScan keyJoint noMark 10911 [⟨0,86⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

theorem key_002_5 : joinScan keyJoint noMark 11599 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_002_to_1 : joinScan keyJoint noMark 8183 [⟨0,171⟩] = some 952 :=
  (cut_octs 8183 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_002_0 key_002_1 rfl

theorem key_002_to_2 : joinScan keyJoint noMark 8183 [⟨0,256⟩] = some 1372 :=
  (cut_octs 8183 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_002_to_1 key_002_2 rfl

theorem key_002_to_3 : joinScan keyJoint noMark 8183 [⟨0,341⟩] = some 1897 :=
  (cut_octs 8183 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_002_to_2 key_002_3 rfl

theorem key_002_to_4 : joinScan keyJoint noMark 8183 [⟨0,427⟩] = some 2324 :=
  (cut_octs 8183 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_002_to_3 key_002_4 rfl

theorem key_002_to_5 : joinScan keyJoint noMark 8183 [⟨0,512⟩] = some 2842 :=
  (cut_octs 8183 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_002_to_4 key_002_5 rfl

/-- **Key piece 2,** the entry of the list `J7.pieces`. -/
theorem key_002 : PieceOK (pieceAt 2) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_002_to_5

end PriceKey
