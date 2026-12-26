import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part032
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part033

/-! Key piece 10 of 128, ranks 43677 to 45044. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_010_4 : joinScan keyJoint noMark 43677 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

theorem key_010_5 : joinScan keyJoint noMark 44365 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_010_to_1 : joinScan keyJoint noMark 40949 [⟨0,171⟩] = some 903 :=
  (cut_octs 40949 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_010_0 key_010_1 rfl

theorem key_010_to_2 : joinScan keyJoint noMark 40949 [⟨0,256⟩] = some 1372 :=
  (cut_octs 40949 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_010_to_1 key_010_2 rfl

theorem key_010_to_3 : joinScan keyJoint noMark 40949 [⟨0,341⟩] = some 1792 :=
  (cut_octs 40949 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_010_to_2 key_010_3 rfl

theorem key_010_to_4 : joinScan keyJoint noMark 40949 [⟨0,427⟩] = some 2275 :=
  (cut_octs 40949 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_010_to_3 key_010_4 rfl

theorem key_010_to_5 : joinScan keyJoint noMark 40949 [⟨0,512⟩] = some 2793 :=
  (cut_octs 40949 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_010_to_4 key_010_5 rfl

/-- **Key piece 10,** the entry of the list `J7.pieces`. -/
theorem key_010 : PieceOK (pieceAt 10) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_010_to_5

end PriceKey
