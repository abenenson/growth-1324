module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.LiteralConstants
public import Growth1324.Lower.Analytic.Slope.Sum.Half.FromTables

/-! # The slope half from chunks by position

The labels are `Real.label` and the rates `Real.ratePos`, both read by position from the
tables. So the keys, the cover and the comparison of the rates are no runs of their own.

* With `Binds f commonRates.rate`, `0 < a` and `b ≤ 60000`, `range_facts` bounds 25 sums for `a ≤ i < b` on acceptance.
* Under the same binding, `list_facts` gives these bounds for distinct positions from 1 through 59999 on acceptance.
* For `P.rates = commonRates` and nondecreasing cuts from 1 to 60000, `rising_of_cuts` uses the chunk tests and final test. The leaf rate
  is `common_leaf`.
* `rising_of_places` uses one chunk of nine positions followed by 5,999 chunks of ten. -/
@[expose] public section
namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Trajectory.SlopePage Eight.Spatial
open Rule.Real (label pointer ratePos commonRates common_rate common_leaf label_promotes label_nil label_mem label_nodes
  label_apart labelsIn listIn list_finset cut_pages wordCut)
noncomputable section

theorem list_facts {f : Frozen Rule.Real.menu} (hf : Binds f commonRates.rate) {I : List ℕ} (nd : I.Nodup)
    (inside : ∀ i ∈ I, 0 < i ∧ i < 60000) {c : Wide} (ok : chunkAt I c = true) :
    WideFacts f (Finset.range 5 ×ˢ (I.map label).toFinset) c := by
  refine chunk_places hf (fun i hi ↦ ?_) ?_ (fun i hi ↦ label_nodes (inside i hi).2)
    (fun i hi b d _ ↦ common_rate b (inside i hi).2 d) (fun i hi d _ ↦ ?_) ok
  · obtain ⟨pos,lt⟩ := inside i hi
    exact Finset.mem_erase.mpr ⟨fun e ↦ pos.ne' ((label_nil lt).mp e),label_mem lt⟩
  · exact List.Nodup.map_on (fun i hi j hj e ↦ label_apart i (inside i hi).2 j (inside j hj).2 e) nd
  obtain ⟨pos,lt⟩ := inside i hi
  rw [label_promotes pos lt]
  exact common_rate true (Rule.Real.drop_lt pos lt) d

theorem range_facts {f : Frozen Rule.Real.menu} (hf : Binds f commonRates.rate) {a b : ℕ} (pos : 0 < a) (hb : b ≤ 60000)
    {c : Wide} (ok : chunkAt (List.range' a (b-a)) c = true) :
    WideFacts f (Finset.range 5 ×ˢ labelsIn a b) c := by
  rw [← list_finset]
  refine list_facts hf List.nodup_range' (fun i hi ↦ ?_) ok
  rw [List.mem_range'_1] at hi
  omega

/-- THE SLOPE HALF FROM CHUNKS OF ANY LENGTHS. Chunk `k` holds the positions `cut k` to `cut (k+1)-1`. -/
theorem rising_of_cuts {P : LawPacket Rule.Real.menu} (rates : P.rates = commonRates) {cut : ℕ → ℕ} {n : ℕ}
    (first : cut 0 = 1) (last : cut n = 60000) (step : ∀ k < n, cut k ≤ cut (k+1)) {c : ℕ → Wide}
    (sums : ∀ k < n, chunkAt (List.range' (cut k) (cut (k+1)-cut k)) (c k) = true)
    (accepted : passes (tested (totalBox (wideSum (Finset.range n) c).mass) (closeWide (wideSum (Finset.range n) c))
      lineCells headCell) = true) : Join.Rising P.law := by
  have leaf : P.rates.rate false Eight.leaf 0 = leafRate := by rw [rates]; exact common_leaf false
  have hf : Binds P.law commonRates.rate := rates ▸ P.binds
  have low : ∀ k ≤ n, 0 < cut k := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih => intro h; have := ih (by omega); have := step k (by omega); omega
  have high : ∀ j k, k + j = n → cut k ≤ 60000 := by
    intro j
    induction j with
    | zero => intro k h; exact ((congrArg cut (show k = n by omega)).trans last).le
    | succ j ih => intro k h; exact (step k (by omega)).trans (ih (k+1) (by omega))
  have w := WideFacts.total (labelPages (cut_pages first last step)) fun k hk ↦
    range_facts hf (a := cut k) (b := cut (k+1)) (low k (Finset.mem_range.mp hk).le)
      (high (n-(k+1)) (k+1) (by have := Finset.mem_range.mp hk; omega)) (sums k (Finset.mem_range.mp hk))
  exact rising_of_total (w.close (Finset.Subset.refl _)) line_facts (head_cell_facts leaf) accepted

/-- The positions from `10*k` through `10*k+9` that lie between 1 and 59999 inclusive. -/
def chunkPlaces (k : ℕ) : List ℕ := List.range' (wordCut 10 k) (wordCut 10 (k+1)-wordCut 10 k)

/-- With `P.rates = commonRates`, use 6,000 chunks of up to ten positions without separate key, cover or per-entry rate checks. -/
theorem rising_of_places {P : LawPacket Rule.Real.menu} (rates : P.rates = commonRates) {c : ℕ → Wide}
    (sums : ∀ k < 6000, chunkAt (chunkPlaces k) (c k) = true)
    (accepted : passes (tested (totalBox (wideSum (Finset.range 6000) c).mass) (closeWide (wideSum (Finset.range 6000) c))
      lineCells headCell) = true) : Join.Rising P.law :=
  rising_of_cuts rates (cut := wordCut 10) (by unfold wordCut; omega) (by unfold wordCut; omega)
    (fun k _ ↦ by unfold wordCut; omega) sums accepted

end
end Domino.Motif.Bind
