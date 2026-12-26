import Growth1324.Upper.Check.Payments.Columns.Gap.WordReader
import Growth1324.Upper.Data.Payments.Columns.Gap
import Growth1324.Upper.Data.Payments.Columns.AllColumns
import Growth1324.Upper.Check.Contours.Close.ProductionBanks

/-! The real words behind the free-gap columns: the 26 columns of `PayOrig.columns`, the feature
rows and walks of `Growth1324.Upper.Data.Payments.Columns.Gap`, and the feature bank of the packet
as one word. All of them are read from imported modules. -/

namespace GapColumns
noncomputable section

/-- The words and the recorded sizes of the 26 free-gap columns. -/
def gapWords : List ℕ := words PayOrig.columns.psi
def gapSizes : List ℕ := sizes PayOrig.columns.psi

/-- One checked block of 64 sites, or of the first `r` of them. -/
abbrev real (c r : ℕ) : Bool := block GapReal.row GapReal.path gapSizes gapWords 64 c r

/-- What the blocks prove for the real tables. -/
abbrev Real (a b : ℕ) : Prop := Good GapReal.row GapReal.path gapSizes gapWords a b

/-- The feature bank as one word of 436,696 fields. -/
def features : ℕ := joined 190650 Tables.phiPart0 Tables.phiPart1 Tables.phiPart2

/-- For each column, a site whose entry has the recorded size. -/
def peaks : List ℕ :=
  [0,1,1,13157,4863,16160,16160,9725,16787,16743,15178,13157,14731,16787,16743,16743,15159,15159,
    16787,13287,16787,16787,16787,16787,16787,16787]

end
end GapColumns
