import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part092
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part093

/-! Key piece 30 of 128, ranks 125589 to 126956. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_030_4 : joinScan keyJoint noMark 125589 [⟨0,86⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

theorem key_030_5 : joinScan keyJoint noMark 126277 [⟨0,85⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

theorem key_030_to_1 : joinScan keyJoint noMark 122861 [⟨0,171⟩] = some 945 :=
  (cut_octs 122861 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_030_0 key_030_1 rfl

theorem key_030_to_2 : joinScan keyJoint noMark 122861 [⟨0,256⟩] = some 1372 :=
  (cut_octs 122861 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_030_to_1 key_030_2 rfl

theorem key_030_to_3 : joinScan keyJoint noMark 122861 [⟨0,341⟩] = some 1890 :=
  (cut_octs 122861 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_030_to_2 key_030_3 rfl

theorem key_030_to_4 : joinScan keyJoint noMark 122861 [⟨0,427⟩] = some 2317 :=
  (cut_octs 122861 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_030_to_3 key_030_4 rfl

theorem key_030_to_5 : joinScan keyJoint noMark 122861 [⟨0,512⟩] = some 2744 :=
  (cut_octs 122861 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_030_to_4 key_030_5 rfl

/-- **Key piece 30,** the entry of the list `J7.pieces`. -/
theorem key_030 : PieceOK (pieceAt 30) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_030_to_5

end PriceKey
