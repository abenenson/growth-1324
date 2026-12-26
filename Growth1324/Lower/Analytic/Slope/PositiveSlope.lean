module

public import Growth1324.Lower.Analytic.Slope.Test.TotalInterval

/-! # The slope half, with the anchor cell used once

`SeenHalf` accepts one integer test of `seenTotal`. `LineHalf` accepts one integer test of
`lineTotal` instead. That cell contracts the fixed line before it multiplies by the anchor cell.
Under the enclosure hypotheses both cells bound the same endpoint slope. The two formulas differ, so this
is a second test next to the old one, not a replacement for it.

`LineHalf` asks for ONE cell around the anchor total `betaV`, from any source. `LineHalf.ofSlices`
uses three slices and the same input facts as `SeenHalf`, with `lineOf` in place of the `seenTotal` test.

Every table, fact and accepted test is a premise. None is supplied here, so this file contains
no unconditional bound. -/
@[expose] public section

namespace Domino.Motif.Eight.Trajectory.SeenJoin
open Station Spatial Set
noncomputable section

variable {m : Menu} (f : Frozen m) {t : Ticks}

/-- With `Binds`, ready ticks and the promoted, stopped and head enclosures, an accepted `lineTotal` test gives a positive endpoint slope. -/
theorem linePositive (hf : Binds f t) (g : readyTicks m t = true)
    {B : Compact.Cell (12+8)} {z l k : Terms 8} {e : ℕ → Forest → Terms 8}
    (p : Bound (lineCell B z l)
      (deriv (fun r ↦ responseMap (axisLine r,promotedTotal f r)) actual.marker))
    (s : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (e d u) (eventSource false u d))
    (h : TermFacts k (tickHead t)) (ok : passes (lineTotal m t B z l e k) = true) :
    Join.Rising f := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact (lineTotalBound f hf g p s h).mem.pos ok.2.1

end
end Domino.Motif.Eight.Trajectory.SeenJoin

namespace Domino.Motif.Bind
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Transport Transport.Gibbs Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

/-- The total cell that `LineHalf` tests. The anchor cell `B`, the cells at anchor zero and the
fixed line are the three arguments that `seenTerms` passes to `joinTerms`. -/
abbrev lineOf (m : Menu) (t : Ticks) (B : Compact.Cell (12+8))
    (z : Arith.Site (SJet (12+8))) (e : ℕ → Forest → Terms 8) (k : Terms 8) :
    Compact.Cell (12+8) :=
  SeenJoin.lineTotal m t B
    (sumTerms (seenRows m) (fun j ↦ (fromTicks t j.1 j.2).toll) fun j ↦ rowAt z 0 j.1 j.2)
    (termsOf (gammaOf z)) e k

/-- The anchor cell from three slices, as in `seenTerms`. -/
abbrev sliceCell (m : Menu) (t : Ticks) (low near far : SliceTable 20) : Compact.Cell (12+8) :=
  tightOf (sourceCell m t low) (sourceCell m t near) (sourceCell m t far)

variable {m : Menu}

/-- `promoted_line_slope` for any cell around the anchor total. -/
theorem anchor_line_slope (P : LawPacket m) (g : readyTicks m P.rates.rate = true)
    {B : Compact.Cell (12+8)} (hb : Bound B (betaV P.law actual.point.2.1)) {N : Finset Forest}
    {z : Arith.Site (SJet (12+8))} (j : JetFacts N z) (sub : m.labels ⊆ N) :
    Bound (SeenJoin.lineCell B
        (sumTerms (seenRows m) (fun j ↦ (fromTicks P.rates.rate j.1 j.2).toll)
          fun j ↦ rowAt z 0 j.1 j.2)
        (termsOf (gammaOf z)))
      (deriv (fun r ↦ responseMap (axisLine r,promotedTotal P.law r)) actual.marker) :=
  SeenJoin.lineBound P.law hb
    (zeroTerms j (bridgeShape P.law) sub fun _ hi ↦ tickToll P.law P.binds hi
      (P.guard g (mem_product.mp hi).1 (mem_product.mp hi).2))
    (gammaTerms j (bridgeShape P.law))

/-- One cell around the anchor total, the jets, the stopped rows, the head, and `accepted` for the
cell `lineOf`. The law occurs in the anchor total and through the packet, whose rates price the
promoted rows, the stopped rows and the head. -/
structure LineHalf (P : LawPacket m) where
  ready : readyTicks m P.rates.rate = true
  anchor : Compact.Cell (12+8)
  anchorFacts : Bound anchor (betaV P.law actual.point.2.1)
  N : Finset Forest
  menu : m.labels ⊆ N
  jets : Arith.Site (SJet (12+8))
  jetFacts : JetFacts N jets
  stopped : ℕ → Forest → Terms 8
  stoppedFacts : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
    TermFacts (stopped d u) (eventSource false u d)
  head : Terms 8
  headFacts : TermFacts head (tickHead P.rates.rate)
  accepted : passes (lineOf m P.rates.rate anchor jets stopped head) = true

variable {P : LawPacket m}

/-- The conclusion of `SeenHalf.rising`, from the other test. -/
theorem LineHalf.rising (h : LineHalf P) : Join.Rising P.law :=
  SeenJoin.linePositive P.law P.binds h.ready
    (anchor_line_slope P h.ready h.anchorFacts h.jetFacts h.menu)
    h.stoppedFacts h.headFacts h.accepted

/-- The anchor premise of `LineHalf` from the twelve source facts. -/
theorem sliceCell_bound (g : readyTicks m P.rates.rate = true) {low near far : SliceTable 20}
    (h : TwelveFacts m low near far) :
    Bound (sliceCell m P.rates.rate low near far) (betaV P.law actual.point.2.1) := by
  obtain ⟨a,c,d⟩ := twelve P g h
  exact tightBound P.law a c d

/-- The route through three slices. Three slice tables stand in the place of the anchor cell, and
`accepted` is the same test. -/
def LineHalf.ofSlices (ready : readyTicks m P.rates.rate = true) {low near far : SliceTable 20}
    (slices : TwelveFacts m low near far) {N : Finset Forest} (menu : m.labels ⊆ N)
    {jets : Arith.Site (SJet (12+8))} (jetFacts : JetFacts N jets)
    {stopped : ℕ → Forest → Terms 8}
    (stoppedFacts : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (stopped d u) (eventSource false u d))
    {head : Terms 8} (headFacts : TermFacts head (tickHead P.rates.rate))
    (accepted : passes (lineOf m P.rates.rate (sliceCell m P.rates.rate low near far)
      jets stopped head) = true) : LineHalf P where
  ready := ready
  anchor := sliceCell m P.rates.rate low near far
  anchorFacts := sliceCell_bound ready slices
  N := N
  menu := menu
  jets := jets
  jetFacts := jetFacts
  stopped := stopped
  stoppedFacts := stoppedFacts
  head := head
  headFacts := headFacts
  accepted := accepted

end
end Domino.Motif.Bind
