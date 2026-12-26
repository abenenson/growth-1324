import Growth1324.Upper.Check.Production.Premises.Presence
import Growth1324.Upper.Check.Contours.Close.ProductionBanks
import Growth1324.Upper.Data.Payments.Columns.AllColumns
import Growth1324.Upper.Check.Payments.Columns.Features.BlockSizes

/-! Presence of every number that the column checks read, before any arithmetic on them.

`Tab.get`, `Bank.nat` and `List.getD` return a default for an absent entry. These tests ask for
the entries themselves. -/
namespace FeatureColumns
open PayTab

/-- All 26 biased feature fields of each of the 16,796 states are stored and nonzero. -/
theorem features_here : PacketJoin.featuresHere _root_.Tables.phi = true := by decide +kernel

/-- The word of column `j` is stored, reaches the field of the last state and ends there. -/
noncomputable def wordHere (s : ℕ) (t : Tab PayPack.Cell) (j : Fin 26) : Bool :=
  match PacketJoin.find t 5 j.val with
  | some c => Nat.blt 0 (c.1.toNat / 2^(s*16795)) && Nat.beq (c.1.toNat / 2^(s*16796)) 0 &&
      decide (0 < c.2)
  | none => false

theorem thin_here : ∀ j, wordHere 152 PayOrig.thinT j = true := by decide +kernel
theorem wide_here : ∀ j, wordHere 480 PayOrig.wideT j = true := by decide +kernel

/-- The table of block sizes has 17 rows of 26 entries, none of them zero. -/
theorem sizes_here : (sizes.length = 17 ∧ sizes.all fun r => decide (r.length = 26 ∧ r.all (0 < ·))) := by
  decide +kernel

end FeatureColumns
