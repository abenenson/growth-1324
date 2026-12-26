import Growth1324.Upper.Check.Payments.Ranges.CutRecords
import Growth1324.Upper.Check.Contours.Production.Windows.FoldBanks
import Growth1324.Upper.Check.Payments.Ranges.Slots.CoarseMasks
import Growth1324.Upper.Check.Payments.Ranges.Slots.FineMasks

/-! The span tests of the price modules, read from the two stored fold banks.

Test `q` covers the sites in `[32*q, min (32*q+32) 16796)`. The rule, the test and its constants are those of
the price modules. Only the source of the records is new: `piece` cuts them out of the bank of the
packet, two sites to a part on the coarse tier and one on the fine tier. -/

namespace RealTables
open PriceSlots

noncomputable def coarseSpan (q : ℕ) : Bool :=
  span _root_.Tables.coarseHalf0 _root_.Tables.coarseHalf1 coarseTurns _root_.Tables.coarseUp
    _root_.Tables.coarseOnes 10 92 7 2 (piece FoldTables.coarseFold 92 2) q (32*q)
    (min 32 (16796-32*q))

noncomputable def fineSpan (q : ℕ) : Bool :=
  span _root_.Tables.fineHalf0 _root_.Tables.fineHalf1 fineTurns _root_.Tables.fineUp
    _root_.Tables.fineOnes 20 174 8 1 (piece FoldTables.fineFold 174 1) q (32*q)
    (min 32 (16796-32*q))

theorem coarse_fits : Fits FoldTables.coarseFold 92 2 :=
  ⟨rfl,rfl,rfl,by decide,(by decide : 2960 ≤ 65536)⟩

theorem fine_fits : Fits FoldTables.fineFold 174 1 :=
  ⟨rfl,rfl,rfl,by decide,(by decide : 2792 ≤ 65536)⟩

/-- Every site of the coarse tier from its 525 tests. -/
theorem coarse_of (ok : ∀ q, q < 525 → coarseSpan q = true) (i : ℕ) (hi : i < 16796) :
    SiteRule _root_.Tables.phi _root_.Tables.coarseLanes _root_.Tables.coarseUp
      FoldTables.coarseFold 10 92 i :=
  sites_of coarse_tools coarse_fits (fun q hq => ok q (by omega)) i hi

/-- Every site of the fine tier from its 525 tests. -/
theorem fine_of (ok : ∀ q, q < 525 → fineSpan q = true) (i : ℕ) (hi : i < 16796) :
    SiteRule _root_.Tables.phi _root_.Tables.fineLanes _root_.Tables.fineUp
      FoldTables.fineFold 20 174 i :=
  sites_of fine_tools fine_fits (fun q hq => ok q (by omega)) i hi

/-- Site 44 of the coarse tier starts in part 0 and ends in part 1, and so does site 23 of the fine
tier. Both lie in the first test module of their tier. -/
theorem crossing : 1480*44/65536 = 0 ∧ (1480*44+1479)/65536 = 1 ∧
    2792*23/65536 = 0 ∧ (2792*23+2791)/65536 = 1 := by decide

end RealTables
