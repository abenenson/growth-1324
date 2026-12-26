import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part190
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part191

/-! Key piece 62 of 128, ranks 256659 to 258026. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_062_4 : joinScan keyJoint noMark 256659 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_062_5 : joinScan keyJoint noMark 257347 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_062_to_1 : joinScan keyJoint noMark 253931 [⟨0,171⟩] = some 1050 :=
  (cut_octs 253931 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_062_0 key_062_1 rfl

theorem key_062_to_2 : joinScan keyJoint noMark 253931 [⟨0,256⟩] = some 1645 :=
  (cut_octs 253931 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_062_to_1 key_062_2 rfl

theorem key_062_to_3 : joinScan keyJoint noMark 253931 [⟨0,341⟩] = some 2240 :=
  (cut_octs 253931 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_062_to_2 key_062_3 rfl

theorem key_062_to_4 : joinScan keyJoint noMark 253931 [⟨0,427⟩] = some 2842 :=
  (cut_octs 253931 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_062_to_3 key_062_4 rfl

theorem key_062_to_5 : joinScan keyJoint noMark 253931 [⟨0,512⟩] = some 3367 :=
  (cut_octs 253931 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_062_to_4 key_062_5 rfl

/-- **Key piece 62,** the entry of the list `J7.pieces`. -/
theorem key_062 : PieceOK (pieceAt 62) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_062_to_5

end PriceKey
