import Growth1324.Upper.Check.Payments.Codes.EntriesPresent
import Growth1324.Upper.Check.Production.Join.PacketReads

/-! The tables of the 23,714 payment codes in the one common packet.

`PayCodes` proves the test of every code for any packet that holds the tables of `PayCodes.Placed`
and names the price tree of `RealPacket`. Both hold for `Y`. The three stored entries of every code
are the field `codes` of `Missing`. -/

namespace RealTables

/-- The tables of the codes stand in the common packet. -/
theorem codes_placed : PayCodes.Placed Y where
  one := PayCodes.one_of_eq one_eq
  edge := rfl
  start := rfl
  out := rfl
  label := rfl
  tags := rfl
  gauge := rfl
  columns := rfl

/-- The common packet names the price tree itself. -/
theorem price_tree : Y.price = RealPacket.priceTab := rfl

/-- **The field `codes` of `Missing Y`.** It says that the entries are stored. No run shows it. -/
theorem codes_here : ∀ i, i < 23714 →
    (Base.here Y.price 15 i && (Base.here Y.tags 15 i && Base.here Y.freeGauge 15 i)) = true :=
  PayCodes.codes_stored price_tree rfl rfl

end RealTables
