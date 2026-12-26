module

public import Growth1324.Lower.Analytic.Slope.Turn.HeadTerm
public import Growth1324.Lower.Analytic.Slope.Test.TotalInterval
public import Growth1324.Lower.Analytic.Slope.Turn.TurnTable

/-! # The head term at the turn as integers

The site `turnSite a` uses its anchor table in the slot `anchor` only. The head does not read that slot.
So the twelve head cells depend on one rate, the single leaf at depth zero, and on no anchor data.

* Section 1: the head at the turn, for every table and with no premise about anchors.
* Section 2: the twelve cells and the contracted head term as written integers, for one leaf rate.
* Section 3: the consequences for a packet that carries this leaf rate, and the two root caps.

The unit of a cell is 1e-20. The packet itself, with its rates and floors, stays a premise. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Forest Station Spatial Arith Finset
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. No anchor enters the head -/

/-- The head cells at the turn for a leaf cell `J`. The dummy table is never read. -/
def turnHead (J : LogCell) : Terms 8 := headTerms (turnSite fun _ _ _ ↦ 0) J

theorem turnHead_eq (a : Det.AnchorTable) (J : LogCell) :
    headTerms (turnSite a) J = turnHead J := rfl

/-- The five slots at the turn, for every table. `turn_frame` and `turn_solves` are closed tests. -/
theorem turn_head_rel (a : Det.AnchorTable) :
    HeadRel (rel := Follow) (turnSite a) pointSite where
  K := turnCoef
  t := turnSize
  shapes := (turnShapes turn_frame).2
  fullA := (turnFull turn_frame turn_solves).2
  fullQ := (turnFull turn_frame turn_solves).1

/-- The only premises are the offset and the leaf charge. -/
theorem turnHead_facts {t : Ticks} (B : Bound offsetCell offset8) {J : LogCell}
    (hJ : Bound J (leafCharge t)) : TermFacts (turnHead J) (tickHead t) :=
  head_terms (turn_head_rel _) B hJ

/-- With `Binds f t` and `TermFacts` for `tickHead t`, contract the head cells to enclose the third slope term. -/
theorem head_slope {m : Menu} (f : Frozen m) {t : Ticks} (hf : Binds f t) {k : Terms 8}
    (h : TermFacts k (tickHead t)) :
    Bound (contract6 SeenJoin.seenFactors k)
      (deriv (knownAlong f (beta8 f actual.point.2.1) axisLine) actual.marker) := by
  have head : TermFacts k (debitSource f) := by
    rw [headFixed hf]
    exact h
  exact debitBound f completedFactors head

end
end Domino.Motif.Eight.Trajectory

/-! ## 2. The cells for one leaf rate -/

namespace Domino.Motif.Eight.Trajectory
open Forest Station Spatial Arith Finset
noncomputable section
set_option maxRecDepth 4096

/-- The single leaf in the exact mode at depth zero, in units of 1e-16. Section 3 takes the equation
with the packet's own rate as a premise. -/
def leafRate : ℤ := 15233849765520000

/-- `log (leafRate/baseN)`. -/
def leafCell : LogCell := ⟨8714985526713933275,8714985526713933295,true⟩

theorem leaf_read : logTicks leafRate Bind.baseN = leafCell := by decide +kernel

/-- The head cells at the turn for `leafRate`. -/
noncomputable def headCell : Terms 8 where
  val := ![
    ⟨-33645086330849037848,-33645086330849037266,true⟩,
    ⟨240418296686744224,240418296686744265,true⟩,
    ⟨-30188648187149923954,-30188648187149923218,true⟩,
    ⟨1472044506108396777,1472044506108396866,true⟩,
    ⟨358759271380066038,358759271380066059,true⟩,
    ⟨567356526263422163,567356526263422195,true⟩]
  slope := ![
    ⟨0,0,true⟩,
    ⟨0,0,true⟩,
    ⟨15187309734449060636,15187309738766269897,true⟩,
    ⟨4915509764512657084,4915509765842906921,true⟩,
    ⟨1067149810255437565,1067149810536168555,true⟩,
    ⟨1626605082795329853,1626605083221282658,true⟩]

theorem head_val_read : (turnHead leafCell).val = headCell.val := by decide +kernel
theorem head_slope_read : (turnHead leafCell).slope = headCell.slope := by decide +kernel

/-- Equality of all twelve cells. No cell is widened. -/
theorem head_read : turnHead leafCell = headCell :=
  congrArg₂ Terms.mk head_val_read head_slope_read

/-- The contracted head term, the last summand of `SeenJoin.lineTotal`. -/
noncomputable def headNumber : Compact.Cell (12+8) :=
  ⟨-157610198304404572010,-157610198268768729468,true⟩

theorem head_total : contract6 SeenJoin.seenFactors headCell = headNumber := by decide +kernel

/-- The width of the contracted cell and upper bounds on the widths of all value and slope cells. -/
theorem head_width : headNumber.hi-headNumber.lo = 35635842542 ∧
    (∀ i, (headCell.val i).hi-(headCell.val i).lo ≤ 736) ∧
    ∀ i, (headCell.slope i).hi-(headCell.slope i).lo ≤ 4317209261 := by
  decide +kernel

end
end Domino.Motif.Eight.Trajectory

/-! ## 3. A packet with this leaf rate, and two root caps -/

namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

variable {m : Menu} {P : LawPacket m}

theorem headCells_leaf (e : P.rates.rate false Eight.leaf 0 = leafRate) (a : Det.AnchorTable) :
    headCells P (turnSite a) = headCell := by
  rw [← head_read,← leaf_read,← e]
  rfl

/-- The leaf guard from the leaf rate alone, without a root cap. -/
theorem leaf_ready (e : P.rates.rate false Eight.leaf 0 = leafRate) : P.LeafReady := by
  have k : ratioGuard leafRate baseN = true := by decide +kernel
  unfold LawPacket.LeafReady
  rw [e]
  exact k

/-- The field `headFacts` for the written cells. The one premise is the leaf rate of the packet. -/
theorem head_cell_facts (e : P.rates.rate false Eight.leaf 0 = leafRate) :
    TermFacts headCell (tickHead P.rates.rate) := by
  rw [← head_read,← leaf_read,← e]
  exact turnHead_facts (offset_bound P.binds) (leafBound (t := P.rates.rate) (leaf_ready e))

/-- If the packet has the stated leaf rate, `headNumber` encloses the derivative of `knownAlong` on the axis line. -/
theorem head_number_bound (e : P.rates.rate false Eight.leaf 0 = leafRate) :
    Bound headNumber
      (deriv (knownAlong P.law (beta8 P.law actual.point.2.1) axisLine) actual.marker) := by
  rw [← head_total]
  exact head_slope P.law P.binds (head_cell_facts e)

/-- The same as a range of reals. -/
theorem head_number_range (e : P.rates.rate false Eight.leaf 0 = leafRate) :
    (-157610198304404572010:ℝ)/10^20 ≤
        deriv (knownAlong P.law (beta8 P.law actual.point.2.1) axisLine) actual.marker ∧
      deriv (knownAlong P.law (beta8 P.law actual.point.2.1) axisLine) actual.marker ≤
        (-157610198268768729468:ℝ)/10^20 := by
  have h := (head_number_bound e).mem
  norm_num only [Compact.Cell.Holds,headNumber,Compact.scale] at h ⊢
  constructor <;> linarith only [h.1,h.2]

/-- One pair of root caps, for depths zero and one, in units of 1e-16. The exact limit for both is `capLimit`. -/
def rootCap0 : ℤ := 21233913000000000
def rootCap1 : ℤ := 14397569000000000

/-- `Banded` for any caps at or below these two. -/
theorem banded_of_caps {R : RateTable} (a : R.cap .nil 0 ≤ rootCap0) (b : R.cap .nil 1 ≤ rootCap1) :
    Banded R :=
  banded_iff.mpr ⟨a.trans (by decide +kernel),b.trans (by decide +kernel)⟩

end
end Domino.Motif.Bind
