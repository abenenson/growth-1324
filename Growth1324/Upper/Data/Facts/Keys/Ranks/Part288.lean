import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part286
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part287

/-! Key piece 94 of 128, ranks 388335 to 389090. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_094_5 : joinScan keyJoint noMark 388335 [⟨246,0⟩] = some 246 := by
  rw [key_quick]
  decide +kernel

theorem key_094_6 : joinScan keyJoint noMark 388581 [⟨245,0⟩] = some 245 := by
  rw [key_quick]
  decide +kernel

theorem key_094_7 : joinScan keyJoint noMark 388826 [⟨241,3⟩] = some 262 := by
  rw [key_quick]
  decide +kernel

theorem key_094_to_1 : joinScan keyJoint noMark 384997 [⟨0,306⟩] = some 2044 :=
  (cut_octs 384997 [] 0 153 153 []).sum (by decide +kernel) (by decide +kernel)
    key_094_0 key_094_1 rfl

theorem key_094_to_2 : joinScan keyJoint noMark 384997 [⟨0,330⟩,⟨207,0⟩] = some 2419 :=
  (cut_octs 384997 [] 0 306 24 [⟨207,0⟩]).sum (by decide +kernel) (by decide +kernel)
    key_094_to_1 key_094_2 rfl

theorem key_094_to_3 : joinScan keyJoint noMark 384997 [⟨0,330⟩,⟨453,0⟩] = some 2665 :=
  (cut_ones 384997 [⟨0,330⟩] 207 246 0 []).sum (by decide +kernel) (by decide +kernel)
    key_094_to_2 key_094_3 rfl

theorem key_094_to_4 : joinScan keyJoint noMark 384997 [⟨0,330⟩,⟨698,0⟩] = some 2910 :=
  (cut_ones 384997 [⟨0,330⟩] 453 245 0 []).sum (by decide +kernel) (by decide +kernel)
    key_094_to_3 key_094_4 rfl

theorem key_094_to_5 : joinScan keyJoint noMark 384997 [⟨0,330⟩,⟨944,0⟩] = some 3156 :=
  (cut_ones 384997 [⟨0,330⟩] 698 246 0 []).sum (by decide +kernel) (by decide +kernel)
    key_094_to_4 key_094_5 rfl

theorem key_094_to_6 : joinScan keyJoint noMark 384997 [⟨0,330⟩,⟨1189,0⟩] = some 3401 :=
  (cut_ones 384997 [⟨0,330⟩] 944 245 0 []).sum (by decide +kernel) (by decide +kernel)
    key_094_to_5 key_094_6 rfl

theorem key_094_to_7 : joinScan keyJoint noMark 384997 [⟨0,330⟩,⟨1430,3⟩] = some 3663 :=
  (cut_ones 384997 [⟨0,330⟩] 1189 241 3 []).sum (by decide +kernel) (by decide +kernel)
    key_094_to_6 key_094_7 rfl

/-- **Key piece 94,** the entry of the list `J7.pieces`. -/
theorem key_094 : PieceOK (pieceAt 94) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_094_to_7

end PriceKey
