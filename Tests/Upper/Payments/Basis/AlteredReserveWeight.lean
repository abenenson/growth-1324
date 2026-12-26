import Growth1324.Upper.Check.Basis.TierRule
import Growth1324.Upper.Check.Basis.StoredColumns
import Growth1324.Upper.Check.Contours.Close.ProductionBanks

/-! One altered reserve weight, and the refusal of the room test of a whole tier. -/
namespace PriceBasis

/-- The weights with the top bit of one record flipped: reserve 7, output 47, first axis. -/
noncomputable def heavy : TableCodec.Bank :=
  { reserve with parts := .leaf (Tables.reservePart0 ^^^ 2^(64*(7*(8*47+7))+63)) }

theorem room_refused : room (rule Tables.phi heavy 16796 48) size = false := by decide +kernel

end PriceBasis
