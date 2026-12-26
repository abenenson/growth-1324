import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part295
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part296

/-! Key piece 97 of 128, ranks 400011 to 401378. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_097_4 : joinScan keyJoint noMark 400011 [⟨0,86⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

theorem key_097_5 : joinScan keyJoint noMark 400699 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_097_to_1 : joinScan keyJoint noMark 397283 [⟨0,171⟩] = some 945 :=
  (cut_octs 397283 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_097_0 key_097_1 rfl

theorem key_097_to_2 : joinScan keyJoint noMark 397283 [⟨0,256⟩] = some 1372 :=
  (cut_octs 397283 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_097_to_1 key_097_2 rfl

theorem key_097_to_3 : joinScan keyJoint noMark 397283 [⟨0,341⟩] = some 1890 :=
  (cut_octs 397283 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_097_to_2 key_097_3 rfl

theorem key_097_to_4 : joinScan keyJoint noMark 397283 [⟨0,427⟩] = some 2317 :=
  (cut_octs 397283 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_097_to_3 key_097_4 rfl

theorem key_097_to_5 : joinScan keyJoint noMark 397283 [⟨0,512⟩] = some 2842 :=
  (cut_octs 397283 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_097_to_4 key_097_5 rfl

/-- **Key piece 97,** the entry of the list `J7.pieces`. -/
theorem key_097 : PieceOK (pieceAt 97) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_097_to_5

end PriceKey
