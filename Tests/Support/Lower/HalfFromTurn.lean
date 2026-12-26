module

public import Growth1324.Lower.Analytic.Slope.Turn.HeadInteger
public import Tests.Support.Lower.LabelSlopes

/-! # `LineHalf` with the guard and the head filled

`LineHalf` asks for one cell around the anchor total. Here its fields `ready`, `head` and `headFacts`
come from two comparisons of root caps and from the site that `LineHalf` already stores.

* `LineHalf.ofBand` takes jets and stopped rows with `JetFacts` and the required `TermFacts`.
* `LineHalf.ofTurn` takes one anchor table, and derives the jets and the stopped rows from it.
* `LineHalf.ofLeaf` also replaces the head by its written cells, for the leaf rate `leafRate`.

The anchor cell, the anchor table and the accepted test stay premises. The conclusion is the one of
`LineHalf.rising`, unchanged. -/
@[expose] public section
namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

variable {m : Menu} {P : LawPacket m}

/-- `LineHalf` without `ready`, `head` and `headFacts`. -/
def LineHalf.ofBand (w : Banded P.rates) {B : Compact.Cell (12+8)}
    (anchorFacts : Bound B (betaV P.law actual.point.2.1)) {N : Finset Forest}
    (menu : m.labels ⊆ N) {z : Arith.Site (SJet (12+8))} (jetFacts : JetFacts N z)
    {e : ℕ → Forest → Terms 8}
    (stoppedFacts : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (e d u) (eventSource false u d))
    (accepted : passes (lineOf m P.rates.rate B z e (headCells P z)) = true) : LineHalf P where
  ready := P.ready_band w
  anchor := B
  anchorFacts := anchorFacts
  N := N
  menu := menu
  jets := z
  jetFacts := jetFacts
  stopped := e
  stoppedFacts := stoppedFacts
  head := headCells P z
  headFacts := head_facts P w jetFacts
  accepted := accepted

/-- The same from one anchor table. The head needs no fact about that table. -/
def LineHalf.ofTurn (w : Banded P.rates) {B : Compact.Cell (12+8)}
    (anchorFacts : Bound B (betaV P.law actual.point.2.1)) {a : Det.AnchorTable}
    (cells : Det.AnchorCells m.labels a)
    (accepted : passes (lineOf m P.rates.rate B (turnSite a) (stoppedOf (turnSite a))
      (headCells P (turnSite a))) = true) : LineHalf P :=
  LineHalf.ofCells (P.ready_band w) B anchorFacts a cells turn_ok (headCells P (turnSite a))
    (head_facts P w (turnFacts (needs_labels m) cells turn_ok)) accepted

/-- The same with the written head cells. The leaf rate is one more premise, and the accepted test
reads `headCell` in place of the head computed from the site. -/
def LineHalf.ofLeaf (w : Banded P.rates) (e : P.rates.rate false Eight.leaf 0 = leafRate)
    {B : Compact.Cell (12+8)} (anchorFacts : Bound B (betaV P.law actual.point.2.1))
    {a : Det.AnchorTable} (cells : Det.AnchorCells m.labels a)
    (accepted : passes (lineOf m P.rates.rate B (turnSite a) (stoppedOf (turnSite a))
      headCell) = true) : LineHalf P :=
  LineHalf.ofCells (P.ready_band w) B anchorFacts a cells turn_ok headCell (head_cell_facts e)
    accepted

set_option maxRecDepth 4096 in
/-- The cell that this accepted test reads: the promoted line, one number per stopped row, and the
one written number of the head. -/
theorem line_head (m : Menu) (t : Ticks) (B : Compact.Cell (12+8)) (a : Det.AnchorTable) :
    lineOf m t B (turnSite a) (stoppedOf (turnSite a)) headCell =
      SeenJoin.lineCell B
        (sumTerms (seenRows m) (fun j ↦ (fromTicks t j.1 j.2).toll)
          fun j ↦ rowAt (turnSite a) 0 j.1 j.2)
        (termsOf (gammaOf (turnSite a)))+numberSum m t (stoppedNumber (turnSite a))+headNumber :=
  (lineTotal_eq B _ _ headCell (turnSite a)).trans (congrArg (_+·) head_total)

end
end Domino.Motif.Bind
