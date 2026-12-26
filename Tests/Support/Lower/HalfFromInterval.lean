module

public import Tests.Support.Lower.UnusedEntries
public import Growth1324.Lower.Analytic.Slope.PositiveSlope

/-! # The slope half with the box as its anchor cell

`LineHalf` takes any cell around the anchor total of the packet's own law. `LineHalf.ofBox` supplies the
box, from the rates and a division of the menu into pages. The other tables and the accepted integer test
stay premises, so this file contains no unconditional bound. -/
@[expose] public section
namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

variable {m : Menu} {P : LawPacket m} {ι : Type} {I : Finset ι} {R : ι → Finset (ℕ × Forest)}

/-- The anchor premise of `LineHalf`, for the law of the packet. -/
theorem boxFacts (g : readyTicks m P.rates.rate = true) (c : Pages (seenRows m) I R) :
    Bound (totalBox (massCell P.rates.rate I R)) (betaV P.law actual.point.2.1) :=
  betaV_cell P.law P.binds g c

/-- `LineHalf` with the box in place of a sum over promoted anchors. -/
def LineHalf.ofBox (ready : readyTicks m P.rates.rate = true) (pages : Pages (seenRows m) I R)
    {N : Finset Forest} (menu : m.labels ⊆ N) {jets : Arith.Site (SJet (12+8))}
    (jetFacts : JetFacts N jets) {stopped : ℕ → Forest → Terms 8}
    (stoppedFacts : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (stopped d u) (eventSource false u d))
    {head : Terms 8} (headFacts : TermFacts head (tickHead P.rates.rate))
    (accepted : passes (lineOf m P.rates.rate (totalBox (massCell P.rates.rate I R))
      jets stopped head) = true) : LineHalf P where
  ready := ready
  anchor := totalBox (massCell P.rates.rate I R)
  anchorFacts := boxFacts ready pages
  N := N
  menu := menu
  jets := jets
  jetFacts := jetFacts
  stopped := stopped
  stoppedFacts := stoppedFacts
  head := head
  headFacts := headFacts
  accepted := accepted

/-- The tested cell does not change when only the promoted slots at a depth change. -/
theorem lineOf_same (t : Ticks) (B : Compact.Cell (12+8)) (z : Arith.Site (SJet (12+8)))
    {a b : Option ℕ → Bool → Forest → SJet (12+8)} (h : SameRead a b)
    (e : ℕ → Forest → Terms 8) (k : Terms 8) :
    lineOf m t B (reanchor z a) e k = lineOf m t B (reanchor z b) e k := by
  have r : (fun j : ℕ × Forest ↦ rowAt (reanchor z a) 0 j.1 j.2) =
      fun j ↦ rowAt (reanchor z b) 0 j.1 j.2 :=
    funext fun j ↦ rowAt_same z h 0 j.1 j.2
  unfold lineOf
  rw [r,gammaOf_same z a b]

/-- The same for the stopped rows, which are the exact states of the site. -/
theorem stopped_same (z : Arith.Site (SJet (12+8)))
    {a b : Option ℕ → Bool → Forest → SJet (12+8)} (h : SameRead a b) (d : ℕ) (u : Forest) :
    termsOf (states (reanchor z a) u (some d)).K = termsOf (states (reanchor z b) u (some d)).K := by
  rw [states_same z h]

end
end Domino.Motif.Bind
