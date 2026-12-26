import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part175
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part176

/-! Key piece 57 of 128, ranks 236179 to 237546. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_057_4 : joinScan keyJoint noMark 236179 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_057_5 : joinScan keyJoint noMark 236867 [⟨0,85⟩] = some 105 := by
  rw [key_quick]
  decide +kernel

theorem key_057_to_1 : joinScan keyJoint noMark 233451 [⟨0,171⟩] = some 1050 :=
  (cut_octs 233451 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_057_0 key_057_1 rfl

theorem key_057_to_2 : joinScan keyJoint noMark 233451 [⟨0,256⟩] = some 1568 :=
  (cut_octs 233451 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_057_to_1 key_057_2 rfl

theorem key_057_to_3 : joinScan keyJoint noMark 233451 [⟨0,341⟩] = some 2086 :=
  (cut_octs 233451 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_057_to_2 key_057_3 rfl

theorem key_057_to_4 : joinScan keyJoint noMark 233451 [⟨0,427⟩] = some 2618 :=
  (cut_octs 233451 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_057_to_3 key_057_4 rfl

theorem key_057_to_5 : joinScan keyJoint noMark 233451 [⟨0,512⟩] = some 2723 :=
  (cut_octs 233451 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_057_to_4 key_057_5 rfl

/-- **Key piece 57,** the entry of the list `J7.pieces`. -/
theorem key_057 : PieceOK (pieceAt 57) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_057_to_5

end PriceKey
