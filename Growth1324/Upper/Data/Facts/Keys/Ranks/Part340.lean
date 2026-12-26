import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part338
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part339

/-! Key piece 111 of 128, ranks 456775 to 458710. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_111_4 : joinScan keyJoint noMark 456775 [⟨0,121⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_111_5 : joinScan keyJoint noMark 457743 [⟨0,121⟩] = some 742 := by
  rw [key_quick]
  decide +kernel

theorem key_111_to_1 : joinScan keyJoint noMark 454618 [⟨0,13⟩,⟨367,0⟩] = some 458 :=
  (cut_ones 454618 [⟨0,13⟩] 173 194 0 []).sum (by decide +kernel) (by decide +kernel)
    key_111_0 key_111_1 rfl

theorem key_111_to_2 : joinScan keyJoint noMark 454618 [⟨0,13⟩,⟨429,82⟩] = some 1059 :=
  (cut_ones 454618 [⟨0,13⟩] 367 62 82 []).sum (by decide +kernel) (by decide +kernel)
    key_111_to_1 key_111_2 rfl

theorem key_111_to_3 : joinScan keyJoint noMark 454618 [⟨0,13⟩,⟨429,203⟩] = some 1696 :=
  (cut_octs 454618 [⟨0,13⟩] 429 82 121 []).sum (by decide +kernel) (by decide +kernel)
    key_111_to_2 key_111_3 rfl

theorem key_111_to_4 : joinScan keyJoint noMark 454618 [⟨0,13⟩,⟨429,324⟩] = some 2291 :=
  (cut_octs 454618 [⟨0,13⟩] 429 203 121 []).sum (by decide +kernel) (by decide +kernel)
    key_111_to_3 key_111_4 rfl

theorem key_111_to_5 : joinScan keyJoint noMark 454618 [⟨0,13⟩,⟨429,445⟩] = some 3033 :=
  (cut_octs 454618 [⟨0,13⟩] 429 324 121 []).sum (by decide +kernel) (by decide +kernel)
    key_111_to_4 key_111_5 rfl

/-- **Key piece 111,** the entry of the list `J7.pieces`. -/
theorem key_111 : PieceOK (pieceAt 111) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_111_to_5

end PriceKey
