import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part304
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part305

/-! Key piece 100 of 128, ranks 412299 to 413666. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_100_4 : joinScan keyJoint noMark 412299 [⟨0,86⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_100_5 : joinScan keyJoint noMark 412987 [⟨0,85⟩] = some 462 := by
  rw [key_quick]
  decide +kernel

theorem key_100_to_1 : joinScan keyJoint noMark 409571 [⟨0,171⟩] = some 1113 :=
  (cut_octs 409571 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_100_0 key_100_1 rfl

theorem key_100_to_2 : joinScan keyJoint noMark 409571 [⟨0,256⟩] = some 1575 :=
  (cut_octs 409571 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_100_to_1 key_100_2 rfl

theorem key_100_to_3 : joinScan keyJoint noMark 409571 [⟨0,341⟩] = some 2065 :=
  (cut_octs 409571 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_100_to_2 key_100_3 rfl

theorem key_100_to_4 : joinScan keyJoint noMark 409571 [⟨0,427⟩] = some 2485 :=
  (cut_octs 409571 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_100_to_3 key_100_4 rfl

theorem key_100_to_5 : joinScan keyJoint noMark 409571 [⟨0,512⟩] = some 2947 :=
  (cut_octs 409571 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_100_to_4 key_100_5 rfl

/-- **Key piece 100,** the entry of the list `J7.pieces`. -/
theorem key_100 : PieceOK (pieceAt 100) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_100_to_5

end PriceKey
