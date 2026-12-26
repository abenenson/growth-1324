import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part044
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part045

/-! Key piece 14 of 128, ranks 60061 to 61428. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_014_4 : joinScan keyJoint noMark 60061 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_014_5 : joinScan keyJoint noMark 60749 [⟨0,85⟩] = some 567 := by
  rw [key_quick]
  decide +kernel

theorem key_014_to_1 : joinScan keyJoint noMark 57333 [⟨0,171⟩] = some 1050 :=
  (cut_octs 57333 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_014_0 key_014_1 rfl

theorem key_014_to_2 : joinScan keyJoint noMark 57333 [⟨0,256⟩] = some 1603 :=
  (cut_octs 57333 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_014_to_1 key_014_2 rfl

theorem key_014_to_3 : joinScan keyJoint noMark 57333 [⟨0,341⟩] = some 2198 :=
  (cut_octs 57333 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_014_to_2 key_014_3 rfl

theorem key_014_to_4 : joinScan keyJoint noMark 57333 [⟨0,427⟩] = some 2800 :=
  (cut_octs 57333 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_014_to_3 key_014_4 rfl

theorem key_014_to_5 : joinScan keyJoint noMark 57333 [⟨0,512⟩] = some 3367 :=
  (cut_octs 57333 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_014_to_4 key_014_5 rfl

/-- **Key piece 14,** the entry of the list `J7.pieces`. -/
theorem key_014 : PieceOK (pieceAt 14) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_014_to_5

end PriceKey
