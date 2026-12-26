module

public import Growth1324.Lower.Analytic.Slope.Turn.ResponseBounds

/-! # A signed integer test over the original frozen support -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

open Spatial Finset Checker.Direct.Cuts

variable {p : ℕ} {m : Menu}

def collect {α : Type} (s : Finset α) (v : α → Compact.Cell p) : Compact.Cell p :=
  ⟨∑ i ∈ s, (v i).lo, ∑ i ∈ s, (v i).hi, decide (∀ i ∈ s, (v i).ok = true)⟩
/-- Summing the cells over a finite set encloses the sum of the values they bound. -/
theorem collectBound {α : Type} {s : Finset α} {v : α → Compact.Cell p} {a : α → ℝ}
    (h : ∀ i ∈ s, Bound (v i) (a i)) : Bound (collect s v) (∑ i ∈ s, a i) := by
  refine ⟨decide_eq_true fun i hi ↦ (h i hi).ok,?_⟩
  simp only [collect,Compact.Cell.Holds,Int.cast_sum,sum_mul]
  exact ⟨sum_le_sum fun i hi ↦ (h i hi).mem.1,sum_le_sum fun i hi ↦ (h i hi).mem.2⟩

structure Prices8 (p : ℕ) where
  toll : Compact.Cell (12+p)
  adjust : Compact.Cell (12+p)

structure Entries8 (p : ℕ) where
  price : Prices8 p
  promoted : Terms p
  stopped : Terms p

structure Book8 (p : ℕ) where
  factors : Factors p
  head : Terms p
  rows : ℕ → Forest → Entries8 p

variable (f : Frozen m)

/-- Use the three actual rates. The predecessor may be the empty label. -/
structure PricesFit (q : Prices8 p) (d : ℕ) (u : Forest) : Prop where
  toll : Bound q.toll (Real.log (f.rate true u d / f.rate true (promote u) d))
  adjust : Bound q.adjust (Real.log (f.rate false u d / f.rate true u d))

structure BookFacts (b : Book8 p) : Prop where
  factors : FactorFacts b.factors
  head : TermFacts b.head (debitSource f)
  prices : ∀ d u, Listed f d u → PricesFit f (b.rows d u).price d u
  promoted : ∀ d u, Listed f d u → TermFacts (b.rows d u).promoted (eventSource true u d)
  stopped : ∀ d u, Listed f d u → TermFacts (b.rows d u).stopped (eventSource false u d)

def charge8 (q : Prices8 p) (P Q : Compact.Cell (12+p)) := q.toll * P + q.adjust * Q

def contribution (b : Book8 p) (d : ℕ) (u : Forest) :=
  let r := b.rows d u
  charge8 r.price (contract6 b.factors r.promoted) (contract6 b.factors r.stopped)

def totalCell (m : Menu) (b : Book8 p) :=
  collect (range 5) (fun d ↦ collect (m.labels.erase .nil) (contribution b d)) +
    contract6 b.factors b.head

def passes (c : Compact.Cell p) := c.ok && decide (0 < c.lo ∧ c.lo ≤ c.hi)

variable {b : Book8 p}

theorem chargeBound {q : Prices8 p} {d : ℕ} {u : Forest} (l : Listed f d u)
    (h : PricesFit f q d u) {P Q : Compact.Cell (12+p)} {v w : ℝ}
    (a : Bound P v) (c : Bound Q w) :
    Bound (charge8 q P Q) ((f.rates d).toll u * v + (f.rates d).adjust u * w) := by
  have k : u ∈ m.labels := (mem_erase.mp l.2).2
  simp only [Rates.toll,Rates.adjust,Frozen.rates,m.exact_label k,m.exact_label (m.closed u k)]
  exact (h.toll.mul a).add (h.adjust.mul c)

theorem contributionBound (h : BookFacts f b) {d : ℕ} {u : Forest} (l : Listed f d u) :
    Bound (contribution b d u)
      ((f.rates d).toll u * deriv (itemAlong axisLine true u d) actual.marker +
       (f.rates d).adjust u * deriv (itemAlong axisLine false u d) actual.marker) := by
  have ne := (mem_erase.mp l.2).1
  exact chargeBound f l (h.prices d u l) (eventBound h.factors ne (h.promoted d u l))
    (eventBound h.factors ne (h.stopped d u l))

theorem actualEnclosure (h : BookFacts f b) :
    Bound (totalCell m b) (endpointSlope f (beta8 f actual.point.2.1)
      actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope) := by
  have e := actual.cert.turn.signed_slope f (beta8 f actual.point.2.1) actual.cert.off actualSmall
  change Bound (totalCell m b) (endpointSlope f (beta8 f actual.point.2.1)
    actual.marker (size8 actual.curve actual.marker) (value8 actual.curve actual.marker) actual.slope)
  rw [e]
  apply Bound.add _ (debitBound f h.factors h.head)
  unfold signedRows
  apply collectBound
  intro d hd
  apply collectBound
  exact fun u hu ↦ contributionBound f h ⟨hd,hu⟩

theorem slopePositive (h : BookFacts f b) (ok : passes (totalCell m b) = true) :
    0 < endpointSlope f (beta8 f actual.point.2.1)
      actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact (actualEnclosure f h).mem.pos ok.2.1

theorem paidReciprocal (h : BookFacts f b) (ok : passes (totalCell m b) = true) :
    ¬ f.Small reciprocal8 := by
  exact reciprocalAtActual f (slopePositive f h ok)

end
end Domino.Motif.Eight.Trajectory
