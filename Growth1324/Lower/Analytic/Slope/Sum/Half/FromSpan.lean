module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.ChunkSpans
public import Growth1324.Lower.Analytic.Slope.Sum.Half.FromMixedChunks

/-! # The slope half from one span

For `P.rates = commonRates`, `rising_of_span` uses one span over chunks 0 through 6859 and the final test on its total to give the
slope half. Only this module needs the soundness of the Boolean. -/
@[expose] public section
namespace Domino.Motif.Bind
open Finset Eight Eight.Trajectory Eight.Trajectory.SlopePage Eight.Spatial Eight.Arith
open Rule.Real (commonRates)
noncomputable section

theorem ok_none {p : ℕ} (v : ℕ → Compact.Cell p) : (collect (range 0) v).ok = true := by
  simp only [collect,decide_eq_true_eq]
  exact fun i hi ↦ absurd (mem_range.mp hi) (Nat.not_lt_zero i)

theorem ok_first {p : ℕ} (n : ℕ) (v : ℕ → Compact.Cell p) :
    (collect (range (n+1)) v).ok = ((v 0).ok && (collect (range n) fun k ↦ v (k+1)).ok) := by
  rw [Bool.eq_iff_iff]
  simp only [collect,decide_eq_true_eq,Bool.and_eq_true,mem_range]
  constructor
  · exact fun h ↦ ⟨h 0 (by omega),fun i hi ↦ h (i+1) (by omega)⟩
  · rintro ⟨h,k⟩ (_|i) hi
    · exact h
    · exact k i (by omega)

theorem collect_none {p : ℕ} (v : ℕ → Compact.Cell p) : collect (range 0) v = .zero := by
  have e := cell_eq (p := p) (sum_range_zero fun i ↦ (v i).lo) (sum_range_zero fun i ↦ (v i).hi) (ok_none v)
  exact e

theorem collect_first {p : ℕ} (n : ℕ) (v : ℕ → Compact.Cell p) :
    collect (range (n+1)) v = v 0+collect (range n) fun k ↦ v (k+1) := by
  have a (g : ℕ → ℤ) : ∑ i ∈ range (n+1), g i = g 0+∑ i ∈ range n, g (i+1) := by rw [sum_range_succ',add_comm]
  have e := cell_eq (p := p) (a fun i ↦ (v i).lo) (a fun i ↦ (v i).hi) (ok_first n v)
  exact e

theorem wide_none (c : ℕ → Wide) : wideSum (range 0) c = noWide := by
  simp only [wideSum,rowSum,collect_none]
  rfl

theorem wide_first (n : ℕ) (c : ℕ → Wide) :
    wideSum (range (n+1)) c = wideAdd (c 0) (wideSum (range n) fun k ↦ c (k+1)) := by
  simp only [wideSum,rowSum,collect_first]
  rfl

theorem wide_list (d : Wide) (l : List Wide) : wideSum (range l.length) (fun k ↦ l.getD k d) = total l := by
  induction l with
  | nil => exact wide_none _
  | cons c l ih =>
    rw [List.length_cons,wide_first]
    exact congrArg (wideAdd c) ih

theorem start_cut (k : ℕ) : startOf k = mixedCut k := rfl

/-- THE SLOPE HALF FROM ONE SPAN OVER ALL 6,860 CHUNKS and the final test on its total. -/
theorem rising_of_span {P : LawPacket Rule.Real.menu} (rates : P.rates = commonRates) {l : List Wide} {s : Wide}
    (h : Span 0 6860 l s)
    (accepted : passes (tested (totalBox s.mass) (closeWide s) lineCells headCell) = true) : Join.Rising P.law := by
  have n : l.length = 6860 := by have := h.chain.long; omega
  have e : wideSum (range 6860) (fun k ↦ l.getD k noWide) = s := by rw [← n,wide_list,h.sum]
  refine rising_of_mixed rates (c := fun k ↦ l.getD k noWide) (fun k hk ↦ ?_) (by rw [e]; exact accepted)
  have r := h.chain.read noWide k (by omega)
  rw [Nat.zero_add] at r
  exact r

end
end Domino.Motif.Bind
