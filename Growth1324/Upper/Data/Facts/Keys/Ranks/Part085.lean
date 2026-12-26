import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part083
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part084

/-! Key piece 27 of 128, ranks 112845 to 114668. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_027_5 : joinScan keyJoint noMark 112845 [⟨246,0⟩] = some 246 := by
  rw [key_quick]
  decide +kernel

theorem key_027_6 : joinScan keyJoint noMark 113091 [⟨218,17⟩] = some 337 := by
  rw [key_quick]
  decide +kernel

theorem key_027_7 : joinScan keyJoint noMark 113445 [⟨0,153⟩] = some 1036 := by
  rw [key_quick]
  decide +kernel

theorem key_027_to_1 : joinScan keyJoint noMark 110575 [⟨0,163⟩,⟨230,0⟩] = some 1371 :=
  (cut_octs 110575 [] 0 153 10 [⟨230,0⟩]).sum (by decide +kernel) (by decide +kernel)
    key_027_0 key_027_1 rfl

theorem key_027_to_2 : joinScan keyJoint noMark 110575 [⟨0,163⟩,⟨475,0⟩] = some 1616 :=
  (cut_ones 110575 [⟨0,163⟩] 230 245 0 []).sum (by decide +kernel) (by decide +kernel)
    key_027_to_1 key_027_2 rfl

theorem key_027_to_3 : joinScan keyJoint noMark 110575 [⟨0,163⟩,⟨721,0⟩] = some 1862 :=
  (cut_ones 110575 [⟨0,163⟩] 475 246 0 []).sum (by decide +kernel) (by decide +kernel)
    key_027_to_2 key_027_3 rfl

theorem key_027_to_4 : joinScan keyJoint noMark 110575 [⟨0,163⟩,⟨966,0⟩] = some 2107 :=
  (cut_ones 110575 [⟨0,163⟩] 721 245 0 []).sum (by decide +kernel) (by decide +kernel)
    key_027_to_3 key_027_4 rfl

theorem key_027_to_5 : joinScan keyJoint noMark 110575 [⟨0,163⟩,⟨1212,0⟩] = some 2353 :=
  (cut_ones 110575 [⟨0,163⟩] 966 246 0 []).sum (by decide +kernel) (by decide +kernel)
    key_027_to_4 key_027_5 rfl

theorem key_027_to_6 : joinScan keyJoint noMark 110575 [⟨0,163⟩,⟨1430,17⟩] = some 2690 :=
  (cut_ones 110575 [⟨0,163⟩] 1212 218 17 []).sum (by decide +kernel) (by decide +kernel)
    key_027_to_5 key_027_6 rfl

theorem key_027_to_7 : joinScan keyJoint noMark 110575 [⟨0,163⟩,⟨1430,170⟩] = some 3726 :=
  (cut_octs 110575 [⟨0,163⟩] 1430 17 153 []).sum (by decide +kernel) (by decide +kernel)
    key_027_to_6 key_027_7 rfl

/-- **Key piece 27,** the entry of the list `J7.pieces`. -/
theorem key_027 : PieceOK (pieceAt 27) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_027_to_7

end PriceKey
