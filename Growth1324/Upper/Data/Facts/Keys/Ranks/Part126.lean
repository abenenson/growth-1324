import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part123
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part124
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part125

/-! Key piece 40 of 128, ranks 165500 to 167914. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_040_7 : joinScan keyJoint noMark 165500 [⟨240,0⟩] = some 240 := by
  rw [key_quick]
  decide +kernel

theorem key_040_8 : joinScan keyJoint noMark 165740 [⟨55,115⟩] = some 860 := by
  rw [key_quick]
  decide +kernel

theorem key_040_9 : joinScan keyJoint noMark 166715 [⟨0,150⟩] = some 1050 := by
  rw [key_quick]
  decide +kernel

theorem key_040_to_1 : joinScan keyJoint noMark 163821 [⟨480,0⟩] = some 480 :=
  (cut_ones 163821 [] 240 240 0 []).sum (by decide +kernel) (by decide +kernel)
    key_040_0 key_040_1 rfl

theorem key_040_to_2 : joinScan keyJoint noMark 163821 [⟨720,0⟩] = some 720 :=
  (cut_ones 163821 [] 480 240 0 []).sum (by decide +kernel) (by decide +kernel)
    key_040_to_1 key_040_2 rfl

theorem key_040_to_3 : joinScan keyJoint noMark 163821 [⟨960,0⟩] = some 960 :=
  (cut_ones 163821 [] 720 240 0 []).sum (by decide +kernel) (by decide +kernel)
    key_040_to_2 key_040_3 rfl

theorem key_040_to_4 : joinScan keyJoint noMark 163821 [⟨1199,0⟩] = some 1199 :=
  (cut_ones 163821 [] 960 239 0 []).sum (by decide +kernel) (by decide +kernel)
    key_040_to_3 key_040_4 rfl

theorem key_040_to_5 : joinScan keyJoint noMark 163821 [⟨1439,0⟩] = some 1439 :=
  (cut_ones 163821 [] 1199 240 0 []).sum (by decide +kernel) (by decide +kernel)
    key_040_to_4 key_040_5 rfl

theorem key_040_to_6 : joinScan keyJoint noMark 163821 [⟨1679,0⟩] = some 1679 :=
  (cut_ones 163821 [] 1439 240 0 []).sum (by decide +kernel) (by decide +kernel)
    key_040_to_5 key_040_6 rfl

theorem key_040_to_7 : joinScan keyJoint noMark 163821 [⟨1919,0⟩] = some 1919 :=
  (cut_ones 163821 [] 1679 240 0 []).sum (by decide +kernel) (by decide +kernel)
    key_040_to_6 key_040_7 rfl

theorem key_040_to_8 : joinScan keyJoint noMark 163821 [⟨1974,115⟩] = some 2779 :=
  (cut_ones 163821 [] 1919 55 115 []).sum (by decide +kernel) (by decide +kernel)
    key_040_to_7 key_040_8 rfl

theorem key_040_to_9 : joinScan keyJoint noMark 163821 [⟨1974,265⟩] = some 3829 :=
  (cut_octs 163821 [] 1974 115 150 []).sum (by decide +kernel) (by decide +kernel)
    key_040_to_8 key_040_9 rfl

/-- **Key piece 40,** the entry of the list `J7.pieces`. -/
theorem key_040 : PieceOK (pieceAt 40) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_040_to_9

end PriceKey
