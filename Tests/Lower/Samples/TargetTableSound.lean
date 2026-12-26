module

public import Growth1324.Lower.Finite.Prices.Bounds.RationalTarget
public import Tests.Lower.Samples.TargetTable
public import Growth1324.Lower.Finite.Prices.Packing.SharedColumnsSound
public import Tests.Lower.Samples.ColumnSumsSound

/-! # Rational targets for the packed chart

The checker certifies the exact reciprocal by cross multiplication.
The two different comparisons use the same lower prices. The ordered
conclusions include the reverse direction and both empty profiles.
-/
@[expose] public section
namespace Domino.Checker.Direct.Chart
open Cuts Cuts.Jump Real
noncomputable section

variable {n d : ℕ} {h : Params}

variable {ps : List (Code × Mark)}

namespace Bracket
open Slice (axis column)

theorem verified : board.verify config = true := (board.cached_eq config).symm.trans accepted

theorem legal (i : Fin reprs.length) : Whole (reprs.get i).1 := by
  simpa only [Bool.and_eq_true,beq_iff_eq,Whole,Normal] using
    List.all_eq_true.mp complete _ (List.get_mem reprs i)

theorem funded : authenticate reprs offer book.h book.db = true :=
  Ledger.cover (Ledger.extend (Ledger.extend (Ledger.extend
    (Ledger.extend toFourteen toTwenty) toTwentyThree) toTwentyFive) lastColumn) (by decide)

/-- The whole 26 by 26 menu, using Taylor for all upper bounds. -/
theorem ordered :
    (menu reprs legal).Checked (1000000/11000001)
      (11000001/1000000 - joint (1000000/11000001) [] []) := by
  obtain ⟨root,valid,eq⟩ := rationalTarget_ok target
  have prices := funded_scores (x := fun p ↦ axis (column p)) (y := column)
    (ps := reprs) (g := board) (h := config) (f := offer) root valid verified funded taylor legal
  rw [den_eq root,eq,inv_div] at prices
  simpa only [Nat.cast_ofNat] using prices

/-- The same ordered comparisons by interpolation with a Taylor fallback. -/
theorem hybrid_ordered :
    (menu reprs legal).Checked (1000000/11000001)
      (11000001/1000000 - joint (1000000/11000001) [] []) := by
  have result := fromLedger (x := fun p ↦ axis (column p)) (y := column)
    (ps := reprs) (g := board) (h := config) (f := offer) target legal verified funded hybrid
  simpa only [Nat.cast_ofNat] using result

end Bracket
end
end Domino.Checker.Direct.Chart
