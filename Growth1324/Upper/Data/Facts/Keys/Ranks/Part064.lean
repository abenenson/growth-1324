import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part062
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part063

/-! Key piece 20 of 128, ranks 84637 to 86004. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_020_4 : joinScan keyJoint noMark 84637 [⟨0,86⟩] = some 504 := by
  rw [key_quick]
  decide +kernel

theorem key_020_5 : joinScan keyJoint noMark 85325 [⟨0,85⟩] = some 497 := by
  rw [key_quick]
  decide +kernel

theorem key_020_to_1 : joinScan keyJoint noMark 81909 [⟨0,171⟩] = some 1183 :=
  (cut_octs 81909 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_020_0 key_020_1 rfl

theorem key_020_to_2 : joinScan keyJoint noMark 81909 [⟨0,256⟩] = some 1680 :=
  (cut_octs 81909 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_020_to_1 key_020_2 rfl

theorem key_020_to_3 : joinScan keyJoint noMark 81909 [⟨0,341⟩] = some 2275 :=
  (cut_octs 81909 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_020_to_2 key_020_3 rfl

theorem key_020_to_4 : joinScan keyJoint noMark 81909 [⟨0,427⟩] = some 2779 :=
  (cut_octs 81909 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_020_to_3 key_020_4 rfl

theorem key_020_to_5 : joinScan keyJoint noMark 81909 [⟨0,512⟩] = some 3276 :=
  (cut_octs 81909 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_020_to_4 key_020_5 rfl

/-- **Key piece 20,** the entry of the list `J7.pieces`. -/
theorem key_020 : PieceOK (pieceAt 20) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_020_to_5

end PriceKey
