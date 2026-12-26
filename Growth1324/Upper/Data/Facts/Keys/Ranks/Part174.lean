import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part172
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part173

/-! Key piece 56 of 128, ranks 232083 to 233450. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_056_4 : joinScan keyJoint noMark 232083 [⟨0,86⟩] = some 441 := by
  rw [key_quick]
  decide +kernel

theorem key_056_5 : joinScan keyJoint noMark 232771 [⟨0,85⟩] = some 364 := by
  rw [key_quick]
  decide +kernel

theorem key_056_to_1 : joinScan keyJoint noMark 229355 [⟨0,171⟩] = some 805 :=
  (cut_octs 229355 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_056_0 key_056_1 rfl

theorem key_056_to_2 : joinScan keyJoint noMark 229355 [⟨0,256⟩] = some 1323 :=
  (cut_octs 229355 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_056_to_1 key_056_2 rfl

theorem key_056_to_3 : joinScan keyJoint noMark 229355 [⟨0,341⟩] = some 1841 :=
  (cut_octs 229355 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_056_to_2 key_056_3 rfl

theorem key_056_to_4 : joinScan keyJoint noMark 229355 [⟨0,427⟩] = some 2282 :=
  (cut_octs 229355 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_056_to_3 key_056_4 rfl

theorem key_056_to_5 : joinScan keyJoint noMark 229355 [⟨0,512⟩] = some 2646 :=
  (cut_octs 229355 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_056_to_4 key_056_5 rfl

/-- **Key piece 56,** the entry of the list `J7.pieces`. -/
theorem key_056 : PieceOK (pieceAt 56) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_056_to_5

end PriceKey
