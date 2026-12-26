import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part151
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part152

/-! Key piece 49 of 128, ranks 203411 to 204778. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_049_4 : joinScan keyJoint noMark 203411 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

theorem key_049_5 : joinScan keyJoint noMark 204099 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_049_to_1 : joinScan keyJoint noMark 200683 [⟨0,171⟩] = some 952 :=
  (cut_octs 200683 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_049_0 key_049_1 rfl

theorem key_049_to_2 : joinScan keyJoint noMark 200683 [⟨0,256⟩] = some 1372 :=
  (cut_octs 200683 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_049_to_1 key_049_2 rfl

theorem key_049_to_3 : joinScan keyJoint noMark 200683 [⟨0,341⟩] = some 1841 :=
  (cut_octs 200683 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_049_to_2 key_049_3 rfl

theorem key_049_to_4 : joinScan keyJoint noMark 200683 [⟨0,427⟩] = some 2324 :=
  (cut_octs 200683 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_049_to_3 key_049_4 rfl

theorem key_049_to_5 : joinScan keyJoint noMark 200683 [⟨0,512⟩] = some 2744 :=
  (cut_octs 200683 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_049_to_4 key_049_5 rfl

/-- **Key piece 49,** the entry of the list `J7.pieces`. -/
theorem key_049 : PieceOK (pieceAt 49) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_049_to_5

end PriceKey
