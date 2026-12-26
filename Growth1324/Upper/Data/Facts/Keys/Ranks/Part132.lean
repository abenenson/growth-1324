import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part130
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part131

/-! Key piece 42 of 128, ranks 174739 to 176106. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_042_4 : joinScan keyJoint noMark 174739 [⟨0,86⟩] = some 287 := by
  rw [key_quick]
  decide +kernel

theorem key_042_5 : joinScan keyJoint noMark 175427 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_042_to_1 : joinScan keyJoint noMark 172011 [⟨0,171⟩] = some 952 :=
  (cut_octs 172011 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_042_0 key_042_1 rfl

theorem key_042_to_2 : joinScan keyJoint noMark 172011 [⟨0,256⟩] = some 1372 :=
  (cut_octs 172011 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_042_to_1 key_042_2 rfl

theorem key_042_to_3 : joinScan keyJoint noMark 172011 [⟨0,341⟩] = some 1694 :=
  (cut_octs 172011 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_042_to_2 key_042_3 rfl

theorem key_042_to_4 : joinScan keyJoint noMark 172011 [⟨0,427⟩] = some 1981 :=
  (cut_octs 172011 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_042_to_3 key_042_4 rfl

theorem key_042_to_5 : joinScan keyJoint noMark 172011 [⟨0,512⟩] = some 2401 :=
  (cut_octs 172011 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_042_to_4 key_042_5 rfl

/-- **Key piece 42,** the entry of the list `J7.pieces`. -/
theorem key_042 : PieceOK (pieceAt 42) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_042_to_5

end PriceKey
