import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part065
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part066

/-! Key piece 21 of 128, ranks 88733 to 90100. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_021_4 : joinScan keyJoint noMark 88733 [⟨0,86⟩] = some 308 := by
  rw [key_quick]
  decide +kernel

theorem key_021_5 : joinScan keyJoint noMark 89421 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_021_to_1 : joinScan keyJoint noMark 86005 [⟨0,171⟩] = some 1099 :=
  (cut_octs 86005 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_021_0 key_021_1 rfl

theorem key_021_to_2 : joinScan keyJoint noMark 86005 [⟨0,256⟩] = some 1694 :=
  (cut_octs 86005 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_021_to_1 key_021_2 rfl

theorem key_021_to_3 : joinScan keyJoint noMark 86005 [⟨0,341⟩] = some 2289 :=
  (cut_octs 86005 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_021_to_2 key_021_3 rfl

theorem key_021_to_4 : joinScan keyJoint noMark 86005 [⟨0,427⟩] = some 2597 :=
  (cut_octs 86005 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_021_to_3 key_021_4 rfl

theorem key_021_to_5 : joinScan keyJoint noMark 86005 [⟨0,512⟩] = some 3192 :=
  (cut_octs 86005 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_021_to_4 key_021_5 rfl

/-- **Key piece 21,** the entry of the list `J7.pieces`. -/
theorem key_021 : PieceOK (pieceAt 21) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_021_to_5

end PriceKey
