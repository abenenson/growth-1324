import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part160
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part161

/-! Key piece 52 of 128, ranks 215699 to 217066. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_052_4 : joinScan keyJoint noMark 215699 [⟨0,86⟩] = some 434 := by
  rw [key_quick]
  decide +kernel

theorem key_052_5 : joinScan keyJoint noMark 216387 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_052_to_1 : joinScan keyJoint noMark 212971 [⟨0,171⟩] = some 952 :=
  (cut_octs 212971 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_052_0 key_052_1 rfl

theorem key_052_to_2 : joinScan keyJoint noMark 212971 [⟨0,256⟩] = some 1372 :=
  (cut_octs 212971 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_052_to_1 key_052_2 rfl

theorem key_052_to_3 : joinScan keyJoint noMark 212971 [⟨0,341⟩] = some 1890 :=
  (cut_octs 212971 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_052_to_2 key_052_3 rfl

theorem key_052_to_4 : joinScan keyJoint noMark 212971 [⟨0,427⟩] = some 2324 :=
  (cut_octs 212971 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_052_to_3 key_052_4 rfl

theorem key_052_to_5 : joinScan keyJoint noMark 212971 [⟨0,512⟩] = some 2744 :=
  (cut_octs 212971 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_052_to_4 key_052_5 rfl

/-- **Key piece 52,** the entry of the list `J7.pieces`. -/
theorem key_052 : PieceOK (pieceAt 52) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_052_to_5

end PriceKey
