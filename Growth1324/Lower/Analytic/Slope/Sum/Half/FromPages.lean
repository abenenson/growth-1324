module

public import Growth1324.Lower.Analytic.Slope.Rows.EnclosingRows

/-! # The slope half from pages that enclose the exact sums

`rising_of_rows` asks for pages of cells that are equal to sums of cells. Here a page `R` with cells `c` only has to
enclose fourteen real numbers: for each slot the exact sum over the rows of `R`, toll times value or slope of the exact
row, adjustment times slope for the stopped rows, and the absolute tolls. How the cells were computed plays no part.

* `SumFacts` is that premise. `total_sums` adds pages.
* `rising_of_sums` is the slope half from it. No table of rows, no rate and no guard is a premise.
* `PageFacts.sums` and `rising_of_rows_again`: the earlier premises imply the new ones, with the same statement.

The pages, the enclosures, the fixed line, the head and the accepted test are premises. This file contains no
unconditional bound. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory.SlopePage
open Forest Station Spatial Arith
noncomputable section

variable {m : Menu} (f : Frozen m)

/-! ## 1. The exact sums -/

/-- The real number of each slot over the rows `R`, at outer anchor zero. -/
def exactSum (R : Finset (ℕ × Forest)) : Slot → ℝ
  | .val i => ∑ j ∈ R, (f.rates j.1).toll j.2*feed (rowLine 0 j.1 j.2) i actual.marker
  | .slope i => ∑ j ∈ R, (f.rates j.1).toll j.2*deriv (feed (rowLine 0 j.1 j.2) i) actual.marker
  | .stopped => ∑ j ∈ R, (f.rates j.1).adjust j.2*deriv (itemAlong axisLine false j.2 j.1) actual.marker
  | .mass => ∑ j ∈ R, |(f.rates j.1).toll j.2|

/-- THE PREMISE OF A PAGE: each of the fourteen cells contains its exact sum. -/
structure SumFacts (R : Finset (ℕ × Forest)) (c : Cells) : Prop where
  cell : ∀ s, Bound (c s) (exactSum f R s)

variable {f}

theorem exact_pages {ι : Type} {rows : Finset (ℕ × Forest)} {I : Finset ι} {R : ι → Finset (ℕ × Forest)}
    (v : Pages rows I R) (s : Slot) : exactSum f rows s = ∑ k ∈ I, exactSum f (R k) s := by
  rw [v.cover]
  cases s <;> exact Finset.sum_biUnion v.apart

/-- Pages add up. -/
theorem total_sums {ι : Type} {rows : Finset (ℕ × Forest)} {I : Finset ι} {R : ι → Finset (ℕ × Forest)}
    {c : ι → Cells} (v : Pages rows I R) (h : ∀ k ∈ I, SumFacts f (R k) (c k)) :
    SumFacts f rows (total I c) := by
  refine ⟨fun s ↦ ?_⟩
  rw [exact_pages v s]
  exact collectBound fun k hk ↦ (h k hk).cell s

/-! ## 2. The parts of the endpoint slope -/

theorem sums_terms {c : Cells} (h : SumFacts f (seenRows m) c) :
    TermFacts ⟨fun i ↦ c (.val i),fun i ↦ c (.slope i)⟩ (atAnchor f 0) := by
  rw [show atAnchor f 0 = rowTotal f 0 from funext (bridgeShape f).zero]
  have e (i : Fin 6) : feed (rowTotal f 0) i = fun r ↦ ∑ j ∈ seenRows m,
      (f.rates j.1).toll j.2*feed (rowLine 0 j.1 j.2) i r := funext fun r ↦ coord_sum _ _ _ i
  refine ⟨fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [e]
    exact h.cell (.val i)
  have k : HasDerivAt (fun r ↦ ∑ j ∈ seenRows m, (f.rates j.1).toll j.2*feed (rowLine 0 j.1 j.2) i r)
      (∑ j ∈ seenRows m, (f.rates j.1).toll j.2*deriv (feed (rowLine 0 j.1 j.2) i) actual.marker)
      actual.marker := HasDerivAt.fun_sum fun j _ ↦
    (coordDiff (row_diff 0 j.1 j.2) i).hasDerivAt.const_mul ((f.rates j.1).toll j.2)
  rw [e,k.deriv]
  exact h.cell (.slope i)

theorem sums_stopped {c : Cells} (h : SumFacts f (seenRows m) c) :
    Bound (c .stopped) (∑ d ∈ Finset.range 5, ∑ u ∈ m.labels.erase .nil,
      (f.rates d).adjust u*deriv (itemAlong axisLine false u d) actual.marker) := by
  have b := h.cell .stopped
  rw [exactSum,seenRows,Finset.sum_product] at b
  exact b

theorem sums_mass {c : Cells} (h : SumFacts f (seenRows m) c) : Bound (c .mass) (tollMass f) := by
  rw [tollMass_rows]
  exact h.cell .mass

/-! ## 3. The earlier premises give the new one -/

/-- A page record with enclosing rows encloses the exact sums. Only the rows of this page are read. -/
theorem PageFacts.sums {t : Ticks} {row stop : Rows} {R : Finset (ℕ × Forest)} {c : Cells}
    (h : PageFacts t row stop R c) (hf : Binds f t) (g : readyTicks m t = true) (sub : R ⊆ seenRows m)
    (rows : ∀ j ∈ R, TermFacts (termsOf (row j.1 j.2)) (rowLine 0 j.1 j.2))
    (stops : ∀ j ∈ R, TermFacts (termsOf (stop j.1 j.2)) (eventSource false j.2 j.1)) : SumFacts f R c := by
  simp only [readyTicks,decide_eq_true_eq] at g
  have guard (j) (hj : j ∈ R) : rowGuard t j.1 j.2 = true :=
    g j.1 (Finset.mem_product.mp (sub hj)).1 j.2 (Finset.mem_product.mp (sub hj)).2
  have toll (j) (hj : j ∈ R) := tickToll f hf (sub hj) (guard j hj)
  refine ⟨fun s ↦ ?_⟩
  rw [← h.cell s]
  cases s with
  | val i => exact collectBound fun j hj ↦ (toll j hj).mul ((rows j hj).val i)
  | slope i => exact collectBound fun j hj ↦ (toll j hj).mul ((rows j hj).slope i)
  | stopped =>
    refine collectBound fun j hj ↦ ?_
    have a := SeenJoin.adjustBound f (listed_of f (sub hj)) (priceFromTicks hf (listed_of f (sub hj)) (guard j hj))
    have e := eventBound completedFactors (Finset.mem_erase.mp (Finset.mem_product.mp (sub hj)).2).1 (stops j hj)
    exact a.mul e
  | mass => exact collectBound fun j hj ↦ (toll j hj).magnitude

end
end Domino.Motif.Eight.Trajectory.SlopePage

/-! ## 4. The slope half -/

namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Trajectory.SlopePage Eight.Spatial
noncomputable section

variable {m : Menu} {P : LawPacket m} {ι : Type} {I : Finset ι} {R : ι → Finset (ℕ × Forest)}
  {c : ι → Cells} {line head : Terms 8}

/-- From one record of the whole menu. -/
theorem rising_of_total {C : Cells} (facts : SumFacts P.law (seenRows m) C)
    (lineFacts : TermFacts line gammaLine) (headFacts : TermFacts head (tickHead P.rates.rate))
    (accepted : passes (tested (totalBox (C .mass)) C line head) = true) : Join.Rising P.law := by
  have h : TermFacts head (debitSource P.law) := by
    rw [headFixed P.binds]
    exact headFacts
  have b : Bound (tested (totalBox (C .mass)) C line head) (endpointSlope P.law (beta8 P.law actual.point.2.1)
      actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope) := by
    rw [SeenJoin.slope_split P.law]
    exact ((SeenJoin.lineBound P.law (totalBoxBound P.law (sums_mass facts)) (sums_terms facts) lineFacts).add
      (sums_stopped facts)).add (debitBound P.law completedFactors h)
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at accepted
  exact b.mem.pos accepted.2.1

/-- THE SLOPE HALF FROM ENCLOSURES. Disjoint pages that cover the listed rows, the exact sums of each page inside its
cells, the fixed line, the head, and one Boolean over literals. -/
theorem rising_of_sums (pages : Pages (seenRows m) I R) (facts : ∀ k ∈ I, SumFacts P.law (R k) (c k))
    (lineFacts : TermFacts line gammaLine) (headFacts : TermFacts head (tickHead P.rates.rate))
    (accepted : passes (tested (totalBox (total I c .mass)) (total I c) line head) = true) : Join.Rising P.law :=
  rising_of_total (total_sums pages facts) lineFacts headFacts accepted

/-- The statement of `rising_of_rows`, now a corollary of `rising_of_sums`. -/
theorem rising_of_rows_again {row stop : Rows} (pages : Pages (seenRows m) I R)
    (facts : ∀ k ∈ I, PageFacts P.rates.rate row stop (R k) (c k)) (rowFacts : RowFacts m row)
    (stoppedFacts : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (termsOf (stop d u)) (eventSource false u d))
    (lineFacts : TermFacts line gammaLine) (headFacts : TermFacts head (tickHead P.rates.rate))
    (accepted : passes (tested (totalBox (total I c .mass)) (total I c) line head) = true) :
    Join.Rising P.law := by
  have g := ready_of_passes (accepted_rows pages facts accepted)
  refine rising_of_sums pages (fun k hk ↦ ?_) lineFacts headFacts accepted
  have sub : R k ⊆ seenRows m := page_sub pages hk
  exact (facts k hk).sums P.binds g sub
    (fun j hj ↦ rowFacts j.1 (mem_range.mp (mem_product.mp (sub hj)).1) j.2 (mem_product.mp (sub hj)).2)
    fun j hj ↦ stoppedFacts j.1 (mem_product.mp (sub hj)).1 j.2 (mem_product.mp (sub hj)).2

/-- The two statements are the same proposition. -/
example {row stop : Rows} : @rising_of_rows_again m P ι I R c line head row stop =
    @rising_of_rows m P ι I R c row stop line head := rfl

end
end Domino.Motif.Bind
