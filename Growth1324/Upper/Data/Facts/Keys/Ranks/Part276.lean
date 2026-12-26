import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part274
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part275

/-! Key piece 90 of 128, ranks 371347 to 372714. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_090_4 : joinScan keyJoint noMark 371347 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_090_5 : joinScan keyJoint noMark 372035 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_090_to_1 : joinScan keyJoint noMark 368619 [⟨0,171⟩] = some 1197 :=
  (cut_octs 368619 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_090_0 key_090_1 rfl

theorem key_090_to_2 : joinScan keyJoint noMark 368619 [⟨0,256⟩] = some 1792 :=
  (cut_octs 368619 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_090_to_1 key_090_2 rfl

theorem key_090_to_3 : joinScan keyJoint noMark 368619 [⟨0,341⟩] = some 2387 :=
  (cut_octs 368619 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_090_to_2 key_090_3 rfl

theorem key_090_to_4 : joinScan keyJoint noMark 368619 [⟨0,427⟩] = some 2989 :=
  (cut_octs 368619 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_090_to_3 key_090_4 rfl

theorem key_090_to_5 : joinScan keyJoint noMark 368619 [⟨0,512⟩] = some 3584 :=
  (cut_octs 368619 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_090_to_4 key_090_5 rfl

/-- **Key piece 90,** the entry of the list `J7.pieces`. -/
theorem key_090 : PieceOK (pieceAt 90) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_090_to_5

end PriceKey
