module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.ByPositionSound
public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.TurnConstants
public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.OverTables

/-! # The Boolean of a chunk at the literal constants

`Growth1324.Lower.Analytic.Slope.Sum.Chunks.ByPositionSound` holds for any constants `E`. Here `E` is the literal
`env`. Its three premises come from `packLaws` and `open_env`, which have none, so nothing is added to the premises of the final theorem. -/
@[expose] public section
namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Trajectory.SlopePage Eight.Spatial
open Eight.Arith.Pack (packLaws LineData LineBlocks MarkLaw env)
open Eight.Arith.Pack.Stored (open_env line_data line_blocks mark_env)
open Checker.Direct.Cuts (nodes)
noncomputable section

theorem env_line : LineData env := line_data packLaws open_env
theorem env_blocks : LineBlocks env := line_blocks packLaws
theorem env_marks : MarkLaw env 18 := mark_env packLaws open_env

/-- `places_facts` for the Boolean `chunkAt`, which reads the tables. -/
theorem chunk_places {m : Menu} {f : Frozen m} {t : Ticks} (hf : Binds f t) {I : List ℕ}
    (listed : ∀ i ∈ I, Rule.Real.label i ∈ m.labels.erase .nil) (nd : (I.map Rule.Real.label).Nodup)
    (le : ∀ i ∈ I, nodes (Rule.Real.label i) ≤ 18)
    (own : ∀ i ∈ I, ∀ b, ∀ d < 5, t b (Rule.Real.label i) d = Int.ofNat (Rule.Real.ratePos b i d))
    (parent : ∀ i ∈ I, ∀ d < 5, t true (promote (Rule.Real.label i)) d =
      Int.ofNat (Rule.Real.ratePos true (Rule.Real.pointer 2 i) d)) {c : Wide} (ok : chunkAt I c = true) :
    WideFacts f (Finset.range 5 ×ˢ (I.map Rule.Real.label).toFinset) c := by
  unfold chunkAt at ok
  exact places_facts packLaws env_line env_blocks env_marks hf listed nd le own parent ok

end
end Domino.Motif.Bind
