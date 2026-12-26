import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part271
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part272

/-! Key piece 89 of 128, ranks 367251 to 368618. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_089_4 : joinScan keyJoint noMark 367251 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_089_5 : joinScan keyJoint noMark 367939 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_089_to_1 : joinScan keyJoint noMark 364523 [⟨0,171⟩] = some 1197 :=
  (cut_octs 364523 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_089_0 key_089_1 rfl

theorem key_089_to_2 : joinScan keyJoint noMark 364523 [⟨0,256⟩] = some 1792 :=
  (cut_octs 364523 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_089_to_1 key_089_2 rfl

theorem key_089_to_3 : joinScan keyJoint noMark 364523 [⟨0,341⟩] = some 2387 :=
  (cut_octs 364523 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_089_to_2 key_089_3 rfl

theorem key_089_to_4 : joinScan keyJoint noMark 364523 [⟨0,427⟩] = some 2989 :=
  (cut_octs 364523 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_089_to_3 key_089_4 rfl

theorem key_089_to_5 : joinScan keyJoint noMark 364523 [⟨0,512⟩] = some 3584 :=
  (cut_octs 364523 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_089_to_4 key_089_5 rfl

/-- **Key piece 89,** the entry of the list `J7.pieces`. -/
theorem key_089 : PieceOK (pieceAt 89) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_089_to_5

end PriceKey
