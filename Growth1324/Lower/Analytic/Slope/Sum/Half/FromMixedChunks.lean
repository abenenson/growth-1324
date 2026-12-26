module

public import Growth1324.Lower.Analytic.Slope.Sum.Half.FromPositions

/-! # The slope half from chunks of ten and chunks of five

The labels are ordered by size. Places 1 to 51407 have at most 13 vertices and go into 5,141 chunks
of ten. Places 51408 to 59999 have 14 to 18 vertices and go into 1,719 chunks of five. The first and the last chunk of each kind
can be shorter. The sizes of the labels are no premise. -/
@[expose] public section
namespace Domino.Motif.Bind
open Eight Eight.Trajectory Eight.Trajectory.SlopePage Eight.Spatial
open Rule.Real (commonRates)
noncomputable section

/-- The first place of chunk `k`. -/
def mixedCut (k : ℕ) : ℕ := if k ≤ 5140 then max 1 (10*k) else min (51408+5*(k-5141)) 60000

/-- With the common rates, test 6,860 chunks of at most ten labels through position 51407 and at most five thereafter, then test their total. -/
theorem rising_of_mixed {P : LawPacket Rule.Real.menu} (rates : P.rates = commonRates) {c : ℕ → Wide}
    (sums : ∀ k < 6860, chunkAt (List.range' (mixedCut k) (mixedCut (k+1)-mixedCut k)) (c k) = true)
    (accepted : passes (tested (totalBox (wideSum (Finset.range 6860) c).mass) (closeWide (wideSum (Finset.range 6860) c))
      lineCells headCell) = true) : Join.Rising P.law :=
  rising_of_cuts rates (cut := mixedCut) (by unfold mixedCut; split <;> omega) (by unfold mixedCut; split <;> omega)
    (fun k _ ↦ by unfold mixedCut; split <;> split <;> omega) sums accepted

end
end Domino.Motif.Bind
