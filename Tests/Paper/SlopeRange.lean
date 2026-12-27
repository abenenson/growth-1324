import Growth1324.Lower.AnalyticHalf
import Growth1324.Lower.Check.FiniteRecord

/-! # Section 5.4, the printed range of the slope

The slope test encloses the number `D` of the paper in one cell and keeps only its sign. Here both ends of the same
cell are compared with the two decimals in the paper: 0.00101 < D < 0.00104. -/

namespace Domino.Motif.Bind.PrintedSlope
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Trajectory.SlopePage Eight.Spatial
open Rule.Real (commonRates common_leaf cut_pages)
noncomputable section
set_option maxRecDepth 100000

/-- The number `D` of the paper, for the law of the stored rates at the first turn of the curve. The second argument is
the constant c = log(zβ/τ) - 10⁻⁸. -/
def D : ℝ :=
  endpointSlope LowerTop.packet.law (beta8 LowerTop.packet.law actual.point.2.1)
    actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope

/-- The slope test of the library is about this number. -/
example : (0 < D) = Join.Rising LowerTop.packet.law := rfl

/-- The tested cell encloses the slope. `rising_of_total` has the same premises and keeps the sign. -/
theorem slope_bound {m : Menu} {P : LawPacket m} {C : Cells} {line head : Terms 8}
    (facts : SumFacts P.law (seenRows m) C) (lineFacts : TermFacts line gammaLine)
    (headFacts : TermFacts head (tickHead P.rates.rate)) :
    Bound (tested (totalBox (C .mass)) C line head) (endpointSlope P.law (beta8 P.law actual.point.2.1)
      actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope) := by
  have h : TermFacts head (debitSource P.law) := by
    rw [headFixed P.binds]
    exact headFacts
  rw [SeenJoin.slope_split P.law]
  exact ((SeenJoin.lineBound P.law (totalBoxBound P.law (sums_mass facts)) (sums_terms facts) lineFacts).add
    (sums_stopped facts)).add (debitBound P.law completedFactors h)

/-- A span over all 6,860 chunks encloses the sums over the whole menu. -/
theorem span_facts {P : LawPacket Rule.Real.menu} (rates : P.rates = commonRates) {l : List Wide} {s : Wide}
    (h : Span 0 6860 l s) : SumFacts P.law (seenRows Rule.Real.menu) (closeWide s) := by
  have n : l.length = 6860 := by have := h.chain.long; omega
  have e : wideSum (range 6860) (fun k ↦ l.getD k noWide) = s := by rw [← n,wide_list,h.sum]
  have hf : Binds P.law commonRates.rate := rates ▸ P.binds
  have first : mixedCut 0 = 1 := by unfold mixedCut; split <;> omega
  have last : mixedCut 6860 = 60000 := by unfold mixedCut; split <;> omega
  have step : ∀ k < 6860, mixedCut k ≤ mixedCut (k+1) := fun k _ ↦ by
    unfold mixedCut; split <;> split <;> omega
  have low (k : ℕ) : 0 < mixedCut k := by unfold mixedCut; split <;> omega
  have high (k : ℕ) : mixedCut k ≤ 60000 := by unfold mixedCut; split <;> omega
  have sums : ∀ k < 6860, chunkAt (List.range' (mixedCut k) (mixedCut (k+1)-mixedCut k)) (l.getD k noWide) = true := by
    intro k hk
    have r := h.chain.read noWide k (by omega)
    rw [Nat.zero_add] at r
    exact r
  have w := WideFacts.total (c := fun k ↦ l.getD k noWide) (labelPages (cut_pages first last step)) fun k hk ↦
    range_facts hf (low k) (high (k+1)) (sums k (Finset.mem_range.mp hk))
  rw [e] at w
  exact w.close (Finset.Subset.refl _)

/-- The cell made from the total of such a span encloses the slope at the common rates. -/
theorem span_bound {P : LawPacket Rule.Real.menu} (rates : P.rates = commonRates) {l : List Wide} {s : Wide}
    (h : Span 0 6860 l s) :
    Bound (tested (totalBox s.mass) (closeWide s) lineCells headCell)
      (endpointSlope P.law (beta8 P.law actual.point.2.1)
        actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope) := by
  have leaf : P.rates.rate false Eight.leaf 0 = leafRate := by rw [rates]; exact common_leaf false
  have mass : closeWide s .mass = s.mass := rfl
  have b := slope_bound (C := closeWide s) (span_facts rates h) line_facts (head_cell_facts leaf)
  rw [mass] at b
  exact b

/-- Both ends of the cell in `slope_accepted`, in units of 10⁻²⁰. -/
theorem cell_ends :
    101*10^15 < (tested (totalBox slopeTotal.mass) (closeWide slopeTotal) lineCells headCell).lo ∧
      (tested (totalBox slopeTotal.mass) (closeWide slopeTotal) lineCells headCell).hi < 104*10^15 := by
  decide +kernel

theorem range_of_cell {c : Compact.Cell (12+8)} {r : ℝ} (h : c.Holds r) (lo : 101*10^15 < c.lo)
    (hi : c.hi < 104*10^15) : 101/100000 < r ∧ r < 104/100000 := by
  obtain ⟨a,b⟩ := h
  have s : ((Compact.scale (12+8) : ℤ) : ℝ) = 10^20 := by norm_num [Compact.scale]
  rw [s] at a b
  have l : (101*10^15 : ℝ) < c.lo := by exact_mod_cast lo
  have u : (c.hi : ℝ) < 104*10^15 := by exact_mod_cast hi
  constructor <;> linarith

/-- The printed range, 0.00101 < D < 0.00104. -/
theorem printed_slope : 101/100000 < D ∧ D < 104/100000 :=
  range_of_cell (span_bound (P := LowerTop.packet) rfl slope_span).mem cell_ends.1 cell_ends.2

/-- info: 'Domino.Motif.Bind.PrintedSlope.printed_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms printed_slope

end
end Domino.Motif.Bind.PrintedSlope
