import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part341
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part342

/-! Key piece 112 of 128, ranks 461439 to 462806. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_112_4 : joinScan keyJoint noMark 461439 [⟨0,86⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_112_5 : joinScan keyJoint noMark 462127 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_112_to_1 : joinScan keyJoint noMark 458711 [⟨0,171⟩] = some 1064 :=
  (cut_octs 458711 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_112_0 key_112_1 rfl

theorem key_112_to_2 : joinScan keyJoint noMark 458711 [⟨0,256⟩] = some 1491 :=
  (cut_octs 458711 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_112_to_1 key_112_2 rfl

theorem key_112_to_3 : joinScan keyJoint noMark 458711 [⟨0,341⟩] = some 2016 :=
  (cut_octs 458711 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_112_to_2 key_112_3 rfl

theorem key_112_to_4 : joinScan keyJoint noMark 458711 [⟨0,427⟩] = some 2534 :=
  (cut_octs 458711 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_112_to_3 key_112_4 rfl

theorem key_112_to_5 : joinScan keyJoint noMark 458711 [⟨0,512⟩] = some 3059 :=
  (cut_octs 458711 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_112_to_4 key_112_5 rfl

/-- **Key piece 112,** the entry of the list `J7.pieces`. -/
theorem key_112 : PieceOK (pieceAt 112) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_112_to_5

end PriceKey
