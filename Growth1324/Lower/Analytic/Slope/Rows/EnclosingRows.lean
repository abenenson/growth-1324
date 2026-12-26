module

public import Growth1324.Lower.Analytic.Slope.Test.PagesTest

/-! # The slope half from any rows that enclose the actual ones

`LineHalf.ofPages` fixes the promoted rows to `rowAt z 0`, the interval recursion at a site. Here `row` is any
family of rows. Its only premise is `RowFacts`: at five depths and at every listed label, the twelve cells
enclose the actual row at outer anchor zero, value and slope along the line.

* Section 1 proves differentiability at the marker along the line for every fixed outer anchor, label and
  depth without further hypotheses. For nonempty labels the row at the true anchor is an event of the turn, and the rows at two anchors
  differ by a multiple of the fixed line.
* Section 2: the toll-weighted total from facts about single rows.
* Section 3 derives `Join.Rising` from pages without a site, a `JetFacts` premise, label closure or a separate `readyTicks` premise.

The division into pages, the page records, the row facts, the stopped facts, the fixed line, the head and the
accepted test are premises. None is supplied here, so this file contains no unconditional bound. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory.SlopePage
open Forest Station Spatial Arith
noncomputable section

/-! ## 1. Rows along the line -/

/-- The row at outer anchor `b` along the line, as six packed coordinates. -/
abbrev rowLine (b : ℝ) (d : ℕ) (u : Forest) (r : ℝ) : Packed :=
  Eight.pack (rowSix b (axisLine r) d u)

/-- The outer anchor enters through the same vector for every nonempty label and every depth at a fixed point. -/
theorem row_anchor (b c : ℝ) (z : Point) (d : ℕ) {u : Forest} (hu : u ≠ .nil) :
    Eight.pack (rowSix b z d u) = Eight.pack (rowSix c z d u)+(b-c) • gammaV z := by
  cases u with
  | nil => exact (hu rfl).elim
  | node x a =>
    have e (t : ℝ) : Eight.pack (rowSix t z d (.node x a)) =
        Eight.pack (finishV z (rowB z d (.node x a)) t (rowF z d (.node x a))) := rfl
    rw [e b,e c,finishV_split _ _ _ b,finishV_split _ _ _ c,sub_smul]
    abel

/-- For a nonempty label the promoted event is the row at its true anchor. This anchor is constant because size is frozen on the line. -/
theorem row_event (d : ℕ) {u : Forest} (hu : u ≠ .nil) :
    eventSource true u d = rowLine (anchored (some d) true u actual.point.2.1) d u := by
  cases u with
  | nil => exact (hu rfl).elim
  | node x a => rfl

/-- Every row at every fixed outer anchor is differentiable along the line at the marker. -/
theorem row_diff (b : ℝ) (d : ℕ) (u : Forest) :
    DifferentiableAt ℝ (rowLine b d u) actual.marker := by
  by_cases hu : u = .nil
  · subst hu
    exact differentiableAt_const (Eight.pack zeroSix)
  have e : rowLine b d u = fun r ↦ eventSource true u d r+
      (b-anchored (some d) true u actual.point.2.1) • gammaLine r := by
    rw [row_event d hu]
    exact funext fun r ↦ row_anchor b _ (axisLine r) d hu
  rw [e]
  exact (eventDiffDirect true hu d).fun_add (gammaLine_diff.fun_const_smul _)

/-! ## 2. The total from single rows -/

variable {m : Menu}

/-- What a store of promoted rows has to prove: the rows at outer anchor zero, for every listed label. -/
abbrev RowFacts (m : Menu) (row : Rows) : Prop :=
  ∀ d < 5, ∀ u ∈ m.labels.erase .nil, TermFacts (termsOf (row d u)) (rowLine 0 d u)

/-- Row enclosures and toll bounds give the total enclosure without a separate jet certificate. -/
theorem rowsBound (f : Frozen m) {q : ℕ} {b : ℝ} {toll : ℕ × Forest → Compact.Cell (12+q)}
    {a : ℕ × Forest → Vec (SJet (12+q))}
    (ht : ∀ j ∈ seenRows m, Bound (toll j) ((f.rates j.1).toll j.2))
    (ha : ∀ j ∈ seenRows m, TermFacts (termsOf (a j)) (rowLine b j.1 j.2)) :
    TermFacts (sumTerms (seenRows m) toll a) (rowTotal f b) := by
  have e (i : Fin 6) : feed (rowTotal f b) i = fun r ↦ ∑ j ∈ seenRows m,
      (f.rates j.1).toll j.2*feed (rowLine b j.1 j.2) i r := funext fun r ↦ coord_sum _ _ _ i
  refine ⟨fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [e]
    exact collectBound fun j hj ↦ (ht j hj).mul ((ha j hj).val i)
  have k : HasDerivAt (fun r ↦ ∑ j ∈ seenRows m, (f.rates j.1).toll j.2*feed (rowLine b j.1 j.2) i r)
      (∑ j ∈ seenRows m, (f.rates j.1).toll j.2*deriv (feed (rowLine b j.1 j.2) i) actual.marker)
      actual.marker := HasDerivAt.fun_sum fun j _ ↦
    (coordDiff (row_diff b j.1 j.2) i).hasDerivAt.const_mul ((f.rates j.1).toll j.2)
  rw [e,k.deriv]
  exact collectBound fun j hj ↦ (ht j hj).mul ((ha j hj).slope i)

end
end Domino.Motif.Eight.Trajectory.SlopePage

/-! ## 3. The slope half -/

namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Trajectory.SlopePage Eight.Spatial
noncomputable section

variable {m : Menu} {P : LawPacket m} {ι : Type} {I : Finset ι} {R : ι → Finset (ℕ × Forest)}
  {c : ι → Cells} {row stop : Rows} {line head : Terms 8}

/-- The page literals give the cell of `linePositive`, for all rows and every anchor cell. -/
theorem accepted_rows (pages : Pages (seenRows m) I R)
    (facts : ∀ k ∈ I, PageFacts P.rates.rate row stop (R k) (c k)) {B : Compact.Cell (12+8)}
    (accepted : passes (tested B (total I c) line head) = true) :
    passes (SeenJoin.lineTotal m P.rates.rate B
      (sumTerms (seenRows m) (fun j ↦ (fromTicks P.rates.rate j.1 j.2).toll) fun j ↦ row j.1 j.2) line
      (fun d u ↦ termsOf (stop d u)) head) = true := by
  rw [lineTotal_eq,total_eq pages facts]
  exact accepted

/-- The slope half from pages of enclosing rows, for any cell `B` around the anchor total. -/
theorem rising_of_rows_at (pages : Pages (seenRows m) I R)
    (facts : ∀ k ∈ I, PageFacts P.rates.rate row stop (R k) (c k)) (rowFacts : RowFacts m row)
    (stoppedFacts : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (termsOf (stop d u)) (eventSource false u d))
    {B : Compact.Cell (12+8)} (anchorFacts : Bound B (betaV P.law actual.point.2.1))
    (lineFacts : TermFacts line gammaLine) (headFacts : TermFacts head (tickHead P.rates.rate))
    (accepted : passes (tested B (total I c) line head) = true) : Join.Rising P.law := by
  have ok := accepted_rows pages facts accepted
  have g := ready_of_passes ok
  have z : TermFacts (sumTerms (seenRows m) (fun j ↦ (fromTicks P.rates.rate j.1 j.2).toll)
      fun j ↦ row j.1 j.2) (atAnchor P.law 0) := by
    rw [show atAnchor P.law 0 = rowTotal P.law 0 from funext (bridgeShape P.law).zero]
    refine rowsBound P.law (fun j hj ↦ ?_) fun j hj ↦ ?_
    · exact tickToll P.law P.binds hj (P.guard g (mem_product.mp hj).1 (mem_product.mp hj).2)
    exact rowFacts j.1 (mem_range.mp (mem_product.mp hj).1) j.2 (mem_product.mp hj).2
  exact SeenJoin.linePositive P.law P.binds g (SeenJoin.lineBound P.law anchorFacts z lineFacts)
    stoppedFacts headFacts ok

/-- THE SLOPE HALF. Pages of any enclosing rows, the fixed line, the head, and one Boolean over literals. -/
theorem rising_of_rows (pages : Pages (seenRows m) I R)
    (facts : ∀ k ∈ I, PageFacts P.rates.rate row stop (R k) (c k)) (rowFacts : RowFacts m row)
    (stoppedFacts : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (termsOf (stop d u)) (eventSource false u d))
    (lineFacts : TermFacts line gammaLine) (headFacts : TermFacts head (tickHead P.rates.rate))
    (accepted : passes (tested (totalBox (total I c .mass)) (total I c) line head) = true) :
    Join.Rising P.law := by
  refine rising_of_rows_at pages facts rowFacts stoppedFacts ?_ lineFacts headFacts accepted
  rw [← mass_eq facts]
  exact betaV_cell P.law P.binds (ready_of_passes (accepted_rows pages facts accepted)) pages

end
end Domino.Motif.Bind
