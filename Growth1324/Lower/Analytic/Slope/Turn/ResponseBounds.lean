module

public import Growth1324.Lower.Analytic.Slope.Turn.SixCoefficients

/-! # Directed first-order response enclosures -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

open Spatial Finset

variable {p : ℕ}

def rescaleSpeed (p : ℕ) : Compact.Cell (12+p) :=
  ⟨speedCell.lo * Compact.scale p,speedCell.hi * Compact.scale p,speedCell.ok⟩

theorem scaledSpeed (p : ℕ) : Bound (rescaleSpeed p) actual.slope := by
  refine ⟨actualSpeed.ok,?_⟩
  have u := mul_le_mul_of_nonneg_right actualSpeed.mem.1 (Compact.Cell.pos p).le
  have v := mul_le_mul_of_nonneg_right actualSpeed.mem.2 (Compact.Cell.pos p).le
  simp only [Compact.Cell.Holds,rescaleSpeed,Compact.scale,pow_add,Int.cast_mul,← mul_assoc]
  exact ⟨u,v⟩

def addSix (a : Fin 6 → Compact.Cell p) : Compact.Cell p :=
  ⟨∑ i, (a i).lo, ∑ i, (a i).hi, decide (∀ i, (a i).ok = true)⟩

theorem sixBound {a : Fin 6 → Compact.Cell p} {v : Fin 6 → ℝ}
    (h : ∀ i, Bound (a i) (v i)) : Bound (addSix a) (∑ i, v i) := by
  refine ⟨decide_eq_true fun i ↦ (h i).ok,?_⟩
  simp only [addSix,Compact.Cell.Holds,Int.cast_sum,sum_mul]
  exact ⟨sum_le_sum fun i _ ↦ (h i).mem.1,sum_le_sum fun i _ ↦ (h i).mem.2⟩

structure Factors (p : ℕ) where
  val : Fin 6 → Compact.Cell (12+p)
  marker : Fin 6 → Compact.Cell (12+p)
  vertical : Fin 6 → Compact.Cell (12+p)

structure Terms (p : ℕ) where
  val : Fin 6 → Compact.Cell (12+p)
  slope : Fin 6 → Compact.Cell (12+p)

structure FactorFacts (b : Factors p) : Prop where
  val : ∀ i, Bound (b.val i) (coefficient i actual.point)
  marker : ∀ i, Bound (b.marker i) (part true (coefficient i) actual.point)
  vertical : ∀ i, Bound (b.vertical i) (part false (coefficient i) actual.point)

structure TermFacts (a : Terms p) (A : ℝ → Packed) : Prop where
  val : ∀ i, Bound (a.val i) (feed A i actual.marker)
  slope : ∀ i, Bound (a.slope i) (deriv (feed A i) actual.marker)

def contract6 (b : Factors p) (a : Terms p) : Compact.Cell (12+p) :=
  addSix fun i ↦ (b.marker i + rescaleSpeed p * b.vertical i) * a.val i + b.val i * a.slope i

variable {a : Terms p} {b : Factors p} {A : ℝ → Packed}
/-- For a differentiable input, factor and term bounds make `contract6` enclose the response derivative along the axis line. -/
theorem contractBound (w : FactorFacts b) (h : TermFacts a A)
    (d : DifferentiableAt ℝ A actual.marker) :
    Bound (contract6 b a) (deriv (fun r ↦ responseMap (axisLine r,A r)) actual.marker) := by
  rw [responseSlope d]
  apply sixBound
  intro i
  exact (((w.marker i).add ((scaledSpeed p).mul (w.vertical i))).mul (h.val i)).add
    ((w.val i).mul (h.slope i))

def eventSource (c : Bool) (u : Forest) (d : ℕ) (r : ℝ) :=
  frozenEvents (axisLine r) c u d
/-- For a nonempty label, contract the factor and event bounds to enclose the derivative of the corresponding item. -/
theorem eventBound (w : FactorFacts b) {c : Bool} {u : Forest} {d : ℕ} (hu : u ≠ .nil)
    (h : TermFacts a (eventSource c u d)) :
    Bound (contract6 b a) (deriv (itemAlong axisLine c u d) actual.marker) := by
  obtain ⟨_,_,_,_,_,e⟩ := actual.cert.turn.event_pair actual.cert.off c u hu d
  exact contractBound w h e.differentiableAt

variable {m : Menu} (f : Frozen m)

def debitSource := knownPart f (beta8 f actual.point.2.1) ∘ axisLine
/-- Contract the factor and debit-source bounds to enclose the derivative of the known term along the axis line. -/
theorem debitBound (w : FactorFacts b) (h : TermFacts a (debitSource f)) :
    Bound (contract6 b a)
      (deriv (knownAlong f (beta8 f actual.point.2.1) axisLine) actual.marker) := by
  have t := actual.cert.turn
  have s := known_smooth f (beta8 f actual.point.2.1) (z := actual.point)
    t.small t.size_pos.le t.upper t.safe
  apply contractBound w h
  apply DifferentiableAt.comp actual.marker _ lineSpeed.differentiableAt
  rw [lineCenter]
  exact s.differentiableAt (by norm_num)

end
end Domino.Motif.Eight.Trajectory
