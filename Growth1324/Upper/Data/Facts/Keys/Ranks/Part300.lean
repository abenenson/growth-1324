import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part298
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part299

/-! Key piece 98 of 128, ranks 404107 to 405474. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_098_4 : joinScan keyJoint noMark 404107 [⟨0,86⟩] = some 301 := by
  rw [key_quick]
  decide +kernel

theorem key_098_5 : joinScan keyJoint noMark 404795 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_098_to_1 : joinScan keyJoint noMark 401379 [⟨0,171⟩] = some 847 :=
  (cut_octs 401379 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_098_0 key_098_1 rfl

theorem key_098_to_2 : joinScan keyJoint noMark 401379 [⟨0,256⟩] = some 1372 :=
  (cut_octs 401379 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_098_to_1 key_098_2 rfl

theorem key_098_to_3 : joinScan keyJoint noMark 401379 [⟨0,341⟩] = some 1869 :=
  (cut_octs 401379 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_098_to_2 key_098_3 rfl

theorem key_098_to_4 : joinScan keyJoint noMark 401379 [⟨0,427⟩] = some 2170 :=
  (cut_octs 401379 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_098_to_3 key_098_4 rfl

theorem key_098_to_5 : joinScan keyJoint noMark 401379 [⟨0,512⟩] = some 2695 :=
  (cut_octs 401379 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_098_to_4 key_098_5 rfl

/-- **Key piece 98,** the entry of the list `J7.pieces`. -/
theorem key_098 : PieceOK (pieceAt 98) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_098_to_5

end PriceKey
