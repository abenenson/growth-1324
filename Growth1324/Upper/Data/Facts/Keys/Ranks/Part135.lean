import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part133
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part134

/-! Key piece 43 of 128, ranks 178835 to 180202. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_043_4 : joinScan keyJoint noMark 178835 [⟨0,86⟩] = some 287 := by
  rw [key_quick]
  decide +kernel

theorem key_043_5 : joinScan keyJoint noMark 179523 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_043_to_1 : joinScan keyJoint noMark 176107 [⟨0,171⟩] = some 952 :=
  (cut_octs 176107 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_043_0 key_043_1 rfl

theorem key_043_to_2 : joinScan keyJoint noMark 176107 [⟨0,256⟩] = some 1372 :=
  (cut_octs 176107 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_043_to_1 key_043_2 rfl

theorem key_043_to_3 : joinScan keyJoint noMark 176107 [⟨0,341⟩] = some 1694 :=
  (cut_octs 176107 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_043_to_2 key_043_3 rfl

theorem key_043_to_4 : joinScan keyJoint noMark 176107 [⟨0,427⟩] = some 1981 :=
  (cut_octs 176107 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_043_to_3 key_043_4 rfl

theorem key_043_to_5 : joinScan keyJoint noMark 176107 [⟨0,512⟩] = some 2401 :=
  (cut_octs 176107 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_043_to_4 key_043_5 rfl

/-- **Key piece 43,** the entry of the list `J7.pieces`. -/
theorem key_043 : PieceOK (pieceAt 43) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_043_to_5

end PriceKey
