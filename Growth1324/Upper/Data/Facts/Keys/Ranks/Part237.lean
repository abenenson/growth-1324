import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part235
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part236

/-! Key piece 77 of 128, ranks 318099 to 319466. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_077_4 : joinScan keyJoint noMark 318099 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_077_5 : joinScan keyJoint noMark 318787 [⟨0,85⟩] = some 511 := by
  rw [key_quick]
  decide +kernel

theorem key_077_to_1 : joinScan keyJoint noMark 315371 [⟨0,171⟩] = some 1057 :=
  (cut_octs 315371 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_077_0 key_077_1 rfl

theorem key_077_to_2 : joinScan keyJoint noMark 315371 [⟨0,256⟩] = some 1582 :=
  (cut_octs 315371 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_077_to_1 key_077_2 rfl

theorem key_077_to_3 : joinScan keyJoint noMark 315371 [⟨0,341⟩] = some 2107 :=
  (cut_octs 315371 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_077_to_2 key_077_3 rfl

theorem key_077_to_4 : joinScan keyJoint noMark 315371 [⟨0,427⟩] = some 2639 :=
  (cut_octs 315371 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_077_to_3 key_077_4 rfl

theorem key_077_to_5 : joinScan keyJoint noMark 315371 [⟨0,512⟩] = some 3150 :=
  (cut_octs 315371 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_077_to_4 key_077_5 rfl

/-- **Key piece 77,** the entry of the list `J7.pieces`. -/
theorem key_077 : PieceOK (pieceAt 77) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_077_to_5

end PriceKey
