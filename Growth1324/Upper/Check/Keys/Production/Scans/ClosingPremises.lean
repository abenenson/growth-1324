import Growth1324.Upper.Data.Keys.Coverage

/-! The four closing premises of `PacketJoin.keys_of_scan` on the 128 pieces of `J7.pieces`.
The declared owner total is 392348 and the list of spare rows is empty. -/
namespace PriceKey
open Graph.Binding Graph.Binding.KeyPack

theorem piece_count : J7.pieces.length = 128 := by decide +kernel

theorem meets : chainJ 0 J7.pieces 520198 J7.owners = true := by
  decide +kernel

theorem spare_none : J7.spare = [] := rfl

theorem owner_sum : J7.owners + J7.spare.length = 392348 := by
  decide +kernel

theorem spare_rising : rising 0 J7.spare = true := by
  decide +kernel

theorem spare_rest (J : Joint) (p : Mask.Plan) : J7.spare.all (restOK J p) = true := by
  rw [spare_none]
  rfl

/-! ### Altered lists -/

def swapped : List Piece → List Piece
  | x::y::zs => y::x::zs
  | zs => zs

/-- The first two pieces exchanged. -/
theorem order_broken : chainJ 0 (swapped J7.pieces) 520198 J7.owners = false := by
  decide +kernel

/-- The last piece dropped. -/
theorem last_dropped : chainJ 0 J7.pieces.dropLast 520198 J7.owners = false := by
  decide +kernel

/-- One owner too many in the total. -/
theorem owner_extra : chainJ 0 J7.pieces 520198 (J7.owners+1) = false := by
  decide +kernel

end PriceKey
