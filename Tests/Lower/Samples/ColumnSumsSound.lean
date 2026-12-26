module

public import Growth1324.Lower.Finite.Prices.Packing.SharedColumns
public import Tests.Lower.Samples.ColumnSums
public import Tests.Lower.Samples.FourteenVerticesSound
public import Growth1324.Lower.Finite.Prices.Bounds.ExponentialGridSound
public import Growth1324.Lower.Finite.Prices.Packing.SharedColumnsSound

/-! # Soundness and coverage of a triangular price table -/
@[expose] public section
namespace Domino.Checker.Direct.Chart
open Cuts Cuts.Jump Real
noncomputable section

namespace Ledger
variable (d : Ledger)

variable {d} {ps : List (Code × Mark)} {f : Quote} {m n : ℕ}

private theorem cover26 (a : d.block ps f 0 14 = true) (b : d.block ps f 14 6 = true)
    (c : d.block ps f 20 3 = true) (e : d.block ps f 23 2 = true)
    (u : d.block ps f 25 1 = true) (size : ps.length ≤ 26) :
    authenticate ps f d.h d.db = true :=
  cover (extend (extend (extend (extend a b) c) e) u) size

end Ledger

namespace Slice

theorem funded : authenticate reprs offer book.h book.db = true :=
  Ledger.cover26 (d := book) (ps := reprs) (f := offer) toFourteen toTwenty
    toTwentyThree toTwentyFive lastColumn (by decide)

end Slice

variable {ps : List (Code × Mark)} {g : Grid} {h : Params} {f : Quote}
    {r : ℝ} {x y : Code → ℕ}

namespace Slice

theorem checked_hybrid :
    Scores (Values.solution config.g (small config.g)) config.g (small config.g) reprs := by
  have law := Values.solves config.g (small config.g)
  have valid := params_valid target root
  have m : Model book.h book.db (Values.solution config.g (small config.g)) (small config.g) :=
    ⟨law,valid,Grid.safe law valid verified (fun p ↦ axis (column p)) column⟩
  exact interpolated (ps := reprs) (f := offer) m funded hybrid

theorem ordered :
    (menu reprs legal).Checked (100000/1100001)
      (1100001/100000 - joint (100000/1100001) [] []) := by
  have h := funded_scores (x := fun p ↦ axis (column p)) (y := column)
    (ps := reprs) (g := board) (h := config) (f := offer) root
    (params_valid target root) verified funded taylor legal
  have eq : rate config.g = 100000/1100001 := by
    norm_num [rate,config,unit]
  rwa [den_eq root,eq,inv_div] at h

end Slice
end
end Domino.Checker.Direct.Chart
