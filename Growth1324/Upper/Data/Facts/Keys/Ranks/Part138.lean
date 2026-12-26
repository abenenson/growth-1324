import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part136
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part137

/-! Key piece 44 of 128, ranks 182931 to 184298. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_044_4 : joinScan keyJoint noMark 182931 [⟨0,86⟩] = some 287 := by
  rw [key_quick]
  decide +kernel

theorem key_044_5 : joinScan keyJoint noMark 183619 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_044_to_1 : joinScan keyJoint noMark 180203 [⟨0,171⟩] = some 952 :=
  (cut_octs 180203 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_044_0 key_044_1 rfl

theorem key_044_to_2 : joinScan keyJoint noMark 180203 [⟨0,256⟩] = some 1372 :=
  (cut_octs 180203 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_044_to_1 key_044_2 rfl

theorem key_044_to_3 : joinScan keyJoint noMark 180203 [⟨0,341⟩] = some 1694 :=
  (cut_octs 180203 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_044_to_2 key_044_3 rfl

theorem key_044_to_4 : joinScan keyJoint noMark 180203 [⟨0,427⟩] = some 1981 :=
  (cut_octs 180203 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_044_to_3 key_044_4 rfl

theorem key_044_to_5 : joinScan keyJoint noMark 180203 [⟨0,512⟩] = some 2401 :=
  (cut_octs 180203 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_044_to_4 key_044_5 rfl

/-- **Key piece 44,** the entry of the list `J7.pieces`. -/
theorem key_044 : PieceOK (pieceAt 44) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_044_to_5

end PriceKey
