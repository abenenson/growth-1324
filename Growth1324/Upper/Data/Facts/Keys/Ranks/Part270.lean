import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part268
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part269

/-! Key piece 88 of 128, ranks 363155 to 364522. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_088_4 : joinScan keyJoint noMark 363155 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_088_5 : joinScan keyJoint noMark 363843 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_088_to_1 : joinScan keyJoint noMark 360427 [⟨0,171⟩] = some 1197 :=
  (cut_octs 360427 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_088_0 key_088_1 rfl

theorem key_088_to_2 : joinScan keyJoint noMark 360427 [⟨0,256⟩] = some 1792 :=
  (cut_octs 360427 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_088_to_1 key_088_2 rfl

theorem key_088_to_3 : joinScan keyJoint noMark 360427 [⟨0,341⟩] = some 2387 :=
  (cut_octs 360427 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_088_to_2 key_088_3 rfl

theorem key_088_to_4 : joinScan keyJoint noMark 360427 [⟨0,427⟩] = some 2989 :=
  (cut_octs 360427 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_088_to_3 key_088_4 rfl

theorem key_088_to_5 : joinScan keyJoint noMark 360427 [⟨0,512⟩] = some 3584 :=
  (cut_octs 360427 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_088_to_4 key_088_5 rfl

/-- **Key piece 88,** the entry of the list `J7.pieces`. -/
theorem key_088 : PieceOK (pieceAt 88) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_088_to_5

end PriceKey
