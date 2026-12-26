module

public import Growth1324.Lower.Analytic.Slope.Test.RateBinding

/-! # A common finite test for the first turn -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

open Forest Finset Checker.Direct.Cuts

structure SourceData where
  factors : Factors 8
  head : Terms 8
  events : Bool → Forest → ℕ → Terms 8

def makeBook (t : Ticks) (a : SourceData) : Book8 8 :=
  ⟨a.factors,a.head,fun d u ↦ ⟨fromTicks t d u,a.events true u d,a.events false u d⟩⟩

def readyTicks (m : Menu) (t : Ticks) :=
  decide (∀ d ∈ range 5, ∀ u ∈ m.labels.erase .nil, rowGuard t d u = true)

def testTicks (m : Menu) (t : Ticks) (a : SourceData) :=
  readyTicks m t && passes (totalCell m (makeBook t a))

structure SourceFacts (m : Menu) (t : Ticks) (a : SourceData) : Prop where
  factors : FactorFacts a.factors
  head : TermFacts a.head (tickHead t)
  events : ∀ d ∈ range 5, ∀ u ∈ m.labels.erase .nil, ∀ c,
    TermFacts (a.events c u d) (eventSource c u d)

variable {m : Menu} {f : Frozen m} {t : Ticks} {a : SourceData}

theorem fromTable (h : Binds f t) (s : SourceFacts m t a) (g : readyTicks m t = true) :
    BookFacts f (makeBook t a) := by
  simp only [readyTicks,decide_eq_true_eq] at g
  refine ⟨s.factors,?_,fun d u l ↦ priceFromTicks h l (g d l.1 u l.2),
    fun d u l ↦ s.events d l.1 u l.2 true,fun d u l ↦ s.events d l.1 u l.2 false⟩
  rw [headFixed h]
  exact s.head

theorem tickPositive (h : Binds f t) (s : SourceFacts m t a) (ok : testTicks m t a = true) :
    0 < endpointSlope f (beta8 f actual.point.2.1)
      actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope := by
  obtain ⟨g,l⟩ := Bool.and_eq_true_iff.mp ok
  exact slopePositive f (fromTable h s g) l

theorem tickHeavy (h : Binds f t) (s : SourceFacts m t a) (ok : testTicks m t a = true) :
    ¬ f.Small reciprocal8 := by
  exact reciprocalAtActual f (tickPositive h s ok)

/-- Exactly the finite fixed-size obstruction to the network upper bound. -/
theorem heavyBlock (h : Binds f t) (s : SourceFacts m t a) (ok : testTicks m t a = true) :
    ∃ i j : ℕ, 0 < i+j ∧ ∃ u : Finset Pair,
      (∀ q ∈ u, nodes q.1 = i ∧ nodes q.2 = j) ∧ 4 < ∑ q ∈ u, f.finalMass reciprocal8 q := by
  by_contra! z
  exact tickHeavy h s ok fun i j l u hu ↦ z i j l u hu

end
end Domino.Motif.Eight.Trajectory
