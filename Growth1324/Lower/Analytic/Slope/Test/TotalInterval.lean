module

public import Growth1324.Lower.Markers.Join.AnalyticHalf

/-! # Contract the fixed line before the wide anchor cell enters

`joinTerms` multiplies all twelve cells of the fixed line by the cell of `betaV`, and
`contract6` then sums twelve separately weighted copies of the anchor interval. The response slope of the fixed line is
close to zero, so the copies nearly cancel, but interval addition cannot see this. Here the
line is contracted first and the anchor cell is used once. The enclosed real number is the
same.

`SeenHalf.accepted` tests `seenTotal`. `LineHalf` tests `lineTotal` in its place. -/
@[expose] public section

namespace Domino.Motif.Eight.Trajectory.SeenJoin
open Station Spatial Set
noncomputable section

variable {m : Menu} (f : Frozen m)

/-- The response slope is affine in the anchor. -/
theorem response_anchor (b : ℝ) :
    deriv (fun r ↦ responseMap (axisLine r,atAnchor f b r)) actual.marker =
      deriv (fun r ↦ responseMap (axisLine r,atAnchor f 0 r)) actual.marker+
        b*deriv (fun r ↦ responseMap (axisLine r,gammaLine r)) actual.marker := by
  have R : ∀ i : Fin 6,
      (part true (coefficient i) actual.point+
          actual.slope*part false (coefficient i) actual.point)*
            feed (atAnchor f b) i actual.marker+
        coefficient i actual.point*deriv (feed (atAnchor f b) i) actual.marker =
      ((part true (coefficient i) actual.point+
          actual.slope*part false (coefficient i) actual.point)*
            feed (atAnchor f 0) i actual.marker+
        coefficient i actual.point*deriv (feed (atAnchor f 0) i) actual.marker)+
      b*((part true (coefficient i) actual.point+
          actual.slope*part false (coefficient i) actual.point)*feed gammaLine i actual.marker+
        coefficient i actual.point*deriv (feed gammaLine i) actual.marker) := by
    intro i
    rw [slope_anchor f b i,congrFun (feed_anchor f b i) actual.marker]
    ring
  refine Eq.trans (responseSlope (atAnchor_diff f b)) ?_
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ R i) ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← responseSlope (atAnchor_diff f 0),
    ← responseSlope gammaLine_diff]

/-- The anchor cell `B` occurs once, after both contractions. -/
def lineCell (B : Compact.Cell (12+8)) (z g : Terms 8) : Compact.Cell (12+8) :=
  contract6 seenFactors z+B*contract6 seenFactors g
/-- Bounds for the anchor, anchor-zero terms and fixed line enclose the promoted response derivative in `lineCell`. -/
theorem lineBound {B : Compact.Cell (12+8)} {z g : Terms 8}
    (hb : Bound B (betaV f actual.point.2.1)) (hz : TermFacts z (atAnchor f 0))
    (hg : TermFacts g gammaLine) :
    Bound (lineCell B z g)
      (deriv (fun r ↦ responseMap (axisLine r,promotedTotal f r)) actual.marker) := by
  rw [promoted_at_anchor f,response_anchor f]
  exact (contractBound completedFactors hz (atAnchor_diff f 0)).add
    (hb.mul (contractBound completedFactors hg gammaLine_diff))

/-- The full cell with the promoted part contracted first. -/
def lineTotal (m : Menu) (t : Ticks) (B : Compact.Cell (12+8)) (z g : Terms 8)
    (e : ℕ → Forest → Terms 8) (k : Terms 8) : Compact.Cell (12+8) :=
  lineCell B z g+stoppedCell m t seenFactors e+contract6 seenFactors k

variable {t : Ticks}
/-- Given `Binds`, `readyTicks` and bounds for the promoted part, stopped rows and head, the total cell encloses the endpoint slope. -/
theorem lineTotalBound (hf : Binds f t) (g : readyTicks m t = true)
    {B : Compact.Cell (12+8)} {z l k : Terms 8} {e : ℕ → Forest → Terms 8}
    (p : Bound (lineCell B z l)
      (deriv (fun r ↦ responseMap (axisLine r,promotedTotal f r)) actual.marker))
    (s : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (e d u) (eventSource false u d))
    (h : TermFacts k (tickHead t)) :
    Bound (lineTotal m t B z l e k) (endpointSlope f (beta8 f actual.point.2.1)
      actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope) := by
  have head : TermFacts k (debitSource f) := by
    rw [headFixed hf]
    exact h
  rw [slope_split f]
  exact (p.add (stoppedBound f hf g completedFactors s)).add (debitBound f completedFactors head)

end
end Domino.Motif.Eight.Trajectory.SeenJoin

namespace Domino.Motif.Bind
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Transport Transport.Gibbs Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

variable {m : Menu} (P : LawPacket m)

/-- The premises of `promoted_client_slope`, unchanged, with the narrow cell. -/
theorem promoted_line_slope (g : readyTicks m P.rates.rate = true)
    {low near far : SliceTable 20} (h : TwelveFacts m low near far) {N : Finset Forest}
    {z : Arith.Site (SJet (12+8))} (j : JetFacts N z) (sub : m.labels ⊆ N) :
    Bound (SeenJoin.lineCell
        (tightOf (sourceCell m P.rates.rate low) (sourceCell m P.rates.rate near)
          (sourceCell m P.rates.rate far))
        (sumTerms (seenRows m) (fun j ↦ (fromTicks P.rates.rate j.1 j.2).toll)
          fun j ↦ rowAt z 0 j.1 j.2)
        (termsOf (gammaOf z)))
      (deriv (fun r ↦ responseMap (axisLine r,promotedTotal P.law r)) actual.marker) := by
  obtain ⟨a,c,d⟩ := twelve P g h
  exact SeenJoin.lineBound P.law (tightBound P.law a c d)
    (zeroTerms j (bridgeShape P.law) sub fun i hi ↦ tickToll P.law P.binds hi
      (P.guard g (mem_product.mp hi).1 (mem_product.mp hi).2))
    (gammaTerms j (bridgeShape P.law))

end
end Domino.Motif.Bind
