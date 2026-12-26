import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part253
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part254

/-! Key piece 83 of 128, ranks 342675 to 344042. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_083_4 : joinScan keyJoint noMark 342675 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_083_5 : joinScan keyJoint noMark 343363 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_083_to_1 : joinScan keyJoint noMark 339947 [⟨0,171⟩] = some 1197 :=
  (cut_octs 339947 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_083_0 key_083_1 rfl

theorem key_083_to_2 : joinScan keyJoint noMark 339947 [⟨0,256⟩] = some 1792 :=
  (cut_octs 339947 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_083_to_1 key_083_2 rfl

theorem key_083_to_3 : joinScan keyJoint noMark 339947 [⟨0,341⟩] = some 2093 :=
  (cut_octs 339947 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_083_to_2 key_083_3 rfl

theorem key_083_to_4 : joinScan keyJoint noMark 339947 [⟨0,427⟩] = some 2695 :=
  (cut_octs 339947 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_083_to_3 key_083_4 rfl

theorem key_083_to_5 : joinScan keyJoint noMark 339947 [⟨0,512⟩] = some 3290 :=
  (cut_octs 339947 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_083_to_4 key_083_5 rfl

/-- **Key piece 83,** the entry of the list `J7.pieces`. -/
theorem key_083 : PieceOK (pieceAt 83) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_083_to_5

end PriceKey
