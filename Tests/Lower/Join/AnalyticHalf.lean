module

public import Growth1324.Lower.Markers.Join.AnalyticHalf
public import Tests.Lower.Samples.TargetTableHalf
public import Tests.Support.Shared.Refuses

/-! # Typed controls for the split law

`refuses` shows only that one term has a wrong type. Each refused term is
followed by the accepted one at the same reducible transparency, so the transparency
alone does not explain the refusal. The statements without `refuses` are
proved. -/
@[expose] public section

namespace Domino.Motif.Bind
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Transport Transport.Gibbs Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

variable {m : Menu} {P : LawPacket m}

/-! ## 1. One law -/

section Law
variable {κ : Type} [Fintype κ] {B : Prices κ} {A : Assignment m B}
  {x y : κ → ℝ} {r : ℝ}

/-- The law stored in the split is literally the packet's law, on both routes. -/
theorem same_law (F : Finite80 P A x y r) (h : SeenHalf P) :
    (splitAtTarget F h).law = P.law := rfl

theorem same_window_law {g : ℕ} (H : Join.SiteHalf P.law g) (w : Join.Window g)
    (h : SeenHalf P) : (splitAtWindow H w h).law = P.law := rfl

/-- A slope half of another packet on the same menu is refused. -/
theorem packet_control {Q : LawPacket m} (F : Finite80 P A x y r) (other : SeenHalf Q)
    (h : SeenHalf P) : (11:ℝ) < stanleyWilf1324 := by
  refuses with_reducible exact eleven_of_seen F other
  have _ := other
  with_reducible exact eleven_of_seen F h

end Law

/-! ## 2. One grid -/

/-- A finite half at the target grid is refused where a window grid is named. -/
theorem grid_refusal {g : ℕ} (old : Join.SiteHalf P.law Join.grid)
    (new : Join.SiteHalf P.law g) (w : Join.Window g) (h : SeenHalf P) :
    (11000001/1000000 : ℝ) < stanleyWilf1324 := by
  refuses with_reducible exact strict_of_seen old w h
  have _ := old
  with_reducible exact strict_of_seen new w h

/-! ## 3. Three parts of one slope -/

section Parts
variable {f : Frozen m} {t : Ticks} {a k k' : Terms 8} {e : ℕ → Forest → Terms 8}

/-- A test that was accepted with other head cells is refused. -/
theorem head_control (hf : Binds f t) (g : readyTicks m t = true)
    (p : Bound (contract6 SeenJoin.seenFactors a)
      (deriv (fun r ↦ responseMap (axisLine r,promotedTotal f r)) actual.marker))
    (s : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (e d u) (eventSource false u d))
    (h : TermFacts k (tickHead t))
    (other : passes (SeenJoin.seenTotal m t a e k') = true)
    (ok : passes (SeenJoin.seenTotal m t a e k) = true) : Join.Rising f := by
  refuses with_reducible exact SeenJoin.positive f hf g p s h other
  have _ := other
  with_reducible exact SeenJoin.positive f hf g p s h ok

/-- Cells of the promoted events are refused in place of the stopped ones. -/
theorem stopped_control (hf : Binds f t) (g : readyTicks m t = true)
    (p : Bound (contract6 SeenJoin.seenFactors a)
      (deriv (fun r ↦ responseMap (axisLine r,promotedTotal f r)) actual.marker))
    (wrong : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (e d u) (eventSource true u d))
    (s : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (e d u) (eventSource false u d))
    (h : TermFacts k (tickHead t))
    (ok : passes (SeenJoin.seenTotal m t a e k) = true) : Join.Rising f := by
  refuses with_reducible exact SeenJoin.positive f hf g p wrong h ok
  have _ := wrong
  with_reducible exact SeenJoin.positive f hf g p s h ok

end Parts

/-- A positive promoted part does not decide the sign of the sum. This is why the enclosure of
`Growth1324.Lower.Markers.Cells.SourceBounds` alone is not enough. -/
theorem promoted_alone : ∃ p s k : ℝ, 0 < p ∧ ¬ 0 < p+s+k :=
  ⟨1,-1,-1,by norm_num,by norm_num⟩

end
end Domino.Motif.Bind
