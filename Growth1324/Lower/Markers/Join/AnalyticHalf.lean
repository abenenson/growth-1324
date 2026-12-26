module

public import Growth1324.Lower.Markers.Join.CommonLaw
public import Growth1324.Lower.Markers.Join.TargetMargin
public import Growth1324.Lower.Analytic.Slope.Test.SlopeTest

/-! # One law for both halves, through the seen route

`Growth1324.Lower.Markers.Cells.SourceBounds` encloses only the promoted part of the endpoint
slope. The full slope also has a stopped part and a head. Section 2 proves that split from the
signed slope at the pin. Section 3 adds the two missing enclosures, with the same tick table.
Section 4 stores the cells of one packet `P`. Section 5 builds `Av1324.SplitLaw` for the law
`P.law`.

The slice tables, jets, stopped and head cells and test evidence are inputs to `SeenHalf`, so this file
contains no unconditional bound. -/
@[expose] public section

namespace Domino.Motif.Eight.Trajectory.SeenJoin
open Station Spatial Set
noncomputable section

/-! ## 1. The response slope of a finite weighted source -/

section Weighted
variable {α : Type} {I : Finset α} {c : α → ℝ} {A : α → ℝ → Packed}

theorem feed_weighted (i : Fin 6) (r : ℝ) :
    feed (fun x ↦ ∑ j ∈ I, c j • A j x) i r = ∑ j ∈ I, c j*feed (A j) i r :=
  coord_sum I c (fun j ↦ A j r) i

theorem speed_weighted (d : ∀ j ∈ I, DifferentiableAt ℝ (A j) actual.marker) (i : Fin 6) :
    deriv (feed (fun x ↦ ∑ j ∈ I, c j • A j x) i) actual.marker =
      ∑ j ∈ I, c j*deriv (feed (A j) i) actual.marker := by
  have e : feed (fun x ↦ ∑ j ∈ I, c j • A j x) i = fun r ↦ ∑ j ∈ I, c j*feed (A j) i r :=
    funext fun r ↦ feed_weighted i r
  have h : HasDerivAt (fun r ↦ ∑ j ∈ I, c j*feed (A j) i r)
      (∑ j ∈ I, c j*deriv (feed (A j) i) actual.marker) actual.marker := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    have x : HasDerivAt (feed (A j) i) (deriv (feed (A j) i) actual.marker) actual.marker :=
      (coordDiff (d j hj) i).hasDerivAt
    exact x.const_mul (c j)
  rw [e]
  exact h.deriv

/-- The response slope is linear in the source. Only differentiability at the turn is used. -/
theorem slope_weighted (d : ∀ j ∈ I, DifferentiableAt ℝ (A j) actual.marker) :
    deriv (fun r ↦ responseMap (axisLine r,∑ j ∈ I, c j • A j r)) actual.marker =
      ∑ j ∈ I, c j*deriv (fun r ↦ responseMap (axisLine r,A j r)) actual.marker := by
  have D : DifferentiableAt ℝ (fun r ↦ ∑ j ∈ I, c j • A j r) actual.marker :=
    DifferentiableAt.fun_sum fun j hj ↦ (d j hj).fun_const_smul (c j)
  have R : ∀ i : Fin 6,
      (part true (coefficient i) actual.point+
          actual.slope*part false (coefficient i) actual.point)*
            feed (fun r ↦ ∑ j ∈ I, c j • A j r) i actual.marker+
        coefficient i actual.point*
          deriv (feed (fun r ↦ ∑ j ∈ I, c j • A j r) i) actual.marker =
      ∑ j ∈ I, c j*((part true (coefficient i) actual.point+
          actual.slope*part false (coefficient i) actual.point)*feed (A j) i actual.marker+
        coefficient i actual.point*deriv (feed (A j) i) actual.marker) := by
    intro i
    rw [feed_weighted (I := I) (c := c) (A := A) i actual.marker,speed_weighted (c := c) d i,
      Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine Eq.trans (responseSlope D) ?_
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ R i) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [responseSlope (d j hj),Finset.mul_sum]

end Weighted

/-! ## 2. Promoted, stopped and head parts of the endpoint slope -/

variable {m : Menu} (f : Frozen m)

theorem total_row (r : ℝ) : promotedTotal f r =
    ∑ j ∈ seenRows m, (f.rates j.1).toll j.2 • eventSource true j.2 j.1 r := by
  have e : promotedTotal f r = tollSum f (fun d u ↦ eventSource true u d r) := rfl
  rw [e]
  unfold tollSum seenRows
  exact Eq.symm (Finset.sum_product ..)

/-- The client's promoted slope is the toll half of the signed rows. -/
theorem promoted_rows :
    deriv (fun r ↦ responseMap (axisLine r,promotedTotal f r)) actual.marker =
      ∑ d ∈ Finset.range 5, ∑ u ∈ m.labels.erase .nil,
        (f.rates d).toll u*deriv (itemAlong axisLine true u d) actual.marker := by
  have e : (fun r ↦ responseMap (axisLine r,promotedTotal f r)) =
      fun r ↦ responseMap (axisLine r,
        ∑ j ∈ seenRows m, (f.rates j.1).toll j.2 • eventSource true j.2 j.1 r) := by
    funext r
    rw [total_row f r]
  have s := slope_weighted (I := seenRows m) (c := fun j ↦ (f.rates j.1).toll j.2)
    (A := fun j ↦ eventSource true j.2 j.1) fun j hj ↦
      eventDiffDirect true (Finset.mem_erase.mp (Finset.mem_product.mp hj).2).1 j.1
  rw [e]
  refine Eq.trans s ?_
  unfold seenRows
  exact Finset.sum_product ..

/-- The full slope at the actual turn. The first term is its promoted part. -/
theorem slope_split :
    endpointSlope f (beta8 f actual.point.2.1)
        actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope =
      deriv (fun r ↦ responseMap (axisLine r,promotedTotal f r)) actual.marker+
        (∑ d ∈ Finset.range 5, ∑ u ∈ m.labels.erase .nil,
          (f.rates d).adjust u*deriv (itemAlong axisLine false u d) actual.marker)+
        deriv (knownAlong f (beta8 f actual.point.2.1) axisLine) actual.marker := by
  have rows : signedRows f (fun c u d ↦ deriv (itemAlong axisLine c u d) actual.marker) =
      deriv (fun r ↦ responseMap (axisLine r,promotedTotal f r)) actual.marker+
        ∑ d ∈ Finset.range 5, ∑ u ∈ m.labels.erase .nil,
          (f.rates d).adjust u*deriv (itemAlong axisLine false u d) actual.marker := by
    rw [promoted_rows f,← Finset.sum_add_distrib]
    unfold signedRows
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact Finset.sum_add_distrib
  have e := actual.cert.turn.signed_slope f (beta8 f actual.point.2.1) actual.cert.off actualSmall
  refine Eq.trans e ?_
  exact congrArg
    (fun x : ℝ ↦ x+deriv (knownAlong f (beta8 f actual.point.2.1) axisLine) actual.marker) rows

/-! ## 3. Enclosures of the two missing parts -/

/-- The bridge's completed factor cells. -/
abbrev seenFactors : Factors 8 := completed emptyEntry singleEntry lastEntry

/-- The stopped rows, with the adjustments read from the same ticks as the tolls. -/
def stoppedCell (m : Menu) (t : Ticks) (F : Factors 8) (e : ℕ → Forest → Terms 8) :
    Compact.Cell (12+8) :=
  collect (Finset.range 5) fun d ↦ collect (m.labels.erase .nil) fun u ↦
    (fromTicks t d u).adjust*contract6 F (e d u)

/-- Promoted terms `a`, stopped terms `e` and head terms `k`. All three parts are added. -/
def seenTotal (m : Menu) (t : Ticks) (a : Terms 8) (e : ℕ → Forest → Terms 8) (k : Terms 8) :
    Compact.Cell (12+8) :=
  contract6 seenFactors a+stoppedCell m t seenFactors e+contract6 seenFactors k

theorem adjustBound {q : ℕ} {Q : Prices8 q} {d : ℕ} {u : Forest} (l : Listed f d u)
    (h : PricesFit f Q d u) : Bound Q.adjust ((f.rates d).adjust u) := by
  have k : u ∈ m.labels := (Finset.mem_erase.mp l.2).2
  simp only [Rates.adjust,Frozen.rates,m.exact_label k]
  exact h.adjust

variable {t : Ticks}

theorem stoppedBound (hf : Binds f t) (g : readyTicks m t = true) {F : Factors 8}
    (w : FactorFacts F) {e : ℕ → Forest → Terms 8}
    (h : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (e d u) (eventSource false u d)) :
    Bound (stoppedCell m t F e)
      (∑ d ∈ Finset.range 5, ∑ u ∈ m.labels.erase .nil,
        (f.rates d).adjust u*deriv (itemAlong axisLine false u d) actual.marker) := by
  simp only [readyTicks,decide_eq_true_eq] at g
  unfold stoppedCell
  refine collectBound fun d hd ↦ collectBound fun u hu ↦ ?_
  have l : Listed f d u := ⟨hd,hu⟩
  exact (adjustBound f l (priceFromTicks hf l (g d hd u hu))).mul
    (eventBound w (Finset.mem_erase.mp hu).1 (h d hd u hu))

/-- An enclosure of the full slope. The premise `p` encloses the promoted part. -/
theorem totalBound (hf : Binds f t) (g : readyTicks m t = true) {a k : Terms 8}
    {e : ℕ → Forest → Terms 8}
    (p : Bound (contract6 seenFactors a)
      (deriv (fun r ↦ responseMap (axisLine r,promotedTotal f r)) actual.marker))
    (s : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (e d u) (eventSource false u d))
    (h : TermFacts k (tickHead t)) :
    Bound (seenTotal m t a e k) (endpointSlope f (beta8 f actual.point.2.1)
      actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope) := by
  have head : TermFacts k (debitSource f) := by
    rw [headFixed hf]
    exact h
  rw [slope_split f]
  exact (p.add (stoppedBound f hf g completedFactors s)).add (debitBound f completedFactors head)

/-- One accepted integer test of the total cell gives the sign. -/
theorem positive (hf : Binds f t) (g : readyTicks m t = true) {a k : Terms 8}
    {e : ℕ → Forest → Terms 8}
    (p : Bound (contract6 seenFactors a)
      (deriv (fun r ↦ responseMap (axisLine r,promotedTotal f r)) actual.marker))
    (s : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (e d u) (eventSource false u d))
    (h : TermFacts k (tickHead t)) (ok : passes (seenTotal m t a e k) = true) :
    Join.Rising f := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact (totalBound f hf g p s h).mem.pos ok.2.1

end
end Domino.Motif.Eight.Trajectory.SeenJoin

/-! ## 4. The cells of one packet -/

namespace Domino.Motif.Bind
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Transport Transport.Gibbs Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

variable {m : Menu}

/-- The term cells in the conclusion of `promoted_client_slope`, by name. -/
abbrev seenTerms (m : Menu) (t : Ticks) (low near far : SliceTable 20)
    (z : Arith.Site (SJet (12+8))) : Terms 8 :=
  joinTerms
    (tightOf (sourceCell m t low) (sourceCell m t near) (sourceCell m t far))
    (sumTerms (seenRows m) (fun j ↦ (fromTicks t j.1 j.2).toll) fun j ↦ rowAt z 0 j.1 j.2)
    (termsOf (gammaOf z))

/-- Everything that the slope of `P.law` needs. The law occurs only through the packet. Its
rates `P.rates.rate` price the promoted rows, the stopped rows and the head. -/
structure SeenHalf (P : LawPacket m) where
  ready : readyTicks m P.rates.rate = true
  low : SliceTable 20
  near : SliceTable 20
  far : SliceTable 20
  slices : TwelveFacts m low near far
  N : Finset Forest
  menu : m.labels ⊆ N
  jets : Arith.Site (SJet (12+8))
  jetFacts : JetFacts N jets
  stopped : ℕ → Forest → Terms 8
  stoppedFacts : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
    TermFacts (stopped d u) (eventSource false u d)
  head : Terms 8
  headFacts : TermFacts head (tickHead P.rates.rate)
  accepted : passes (SeenJoin.seenTotal m P.rates.rate
    (seenTerms m P.rates.rate low near far jets) stopped head) = true

variable {P : LawPacket m}

/-- The slope premise of both joins, at the packet's law. -/
theorem SeenHalf.rising (h : SeenHalf P) : Join.Rising P.law :=
  SeenJoin.positive P.law P.binds h.ready
    (promoted_client_slope P h.ready h.slices h.jetFacts h.menu)
    h.stoppedFacts h.headFacts h.accepted

/-! ## 5. The split law -/

section Split
variable {κ : Type} [Fintype κ] {B : Prices κ} {A : Assignment m B}
  {x y : κ → ℝ} {r : ℝ}

/-- Both halves at the exact target 11.000001 and at the one law `P.law`. -/
def splitAtTarget (F : Finite80 P A x y r) (h : SeenHalf P) : Av1324.SplitLaw where
  menu := m
  law := P.law
  light low := by
    rw [← Av1324.reciprocal_eq]
    exact F.small low
  heavy := Av1324.heavy_of_slope h.rising

theorem eleven_of_seen (F : Finite80 P A x y r) (h : SeenHalf P) :
    (11:ℝ) < stanleyWilf1324 :=
  (splitAtTarget F h).eleven_lt

end Split

/-! ## 6. A finite half at a grid of the window

`Small (rate g)` is weaker than `Small reciprocal8` when `g` lies in the window. The finite
half at `g` therefore does not prove the `light` field directly. Together with the slope it
gives the strict bound, which contradicts the premise of `light`. The field below is proved by
that contradiction, and the stronger strict bound is stated on its own. -/

theorem strict_of_seen {g : ℕ} (H : Join.SiteHalf P.law g) (w : Join.Window g)
    (h : SeenHalf P) : (11000001/1000000 : ℝ) < stanleyWilf1324 :=
  H.strict w h.rising

def splitAtWindow {g : ℕ} (H : Join.SiteHalf P.law g) (w : Join.Window g) (h : SeenHalf P) :
    Av1324.SplitLaw where
  menu := m
  law := P.law
  light low := (lt_asymm low (strict_of_seen H w h)).elim
  heavy := Av1324.heavy_of_slope h.rising

end
end Domino.Motif.Bind
