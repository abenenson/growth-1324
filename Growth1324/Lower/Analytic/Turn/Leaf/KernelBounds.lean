module

public import Growth1324.Lower.Analytic.Turn.Leaf.PredecessorsTwelve
public import Growth1324.Lower.Analytic.Turn.Leaf.PredecessorsThirtyOne

/-! # Spatial kernel enclosures and stationary slope bounds -/
@[expose] public section
namespace Domino.Motif.Eight.JetExpr
open Station SourceBox Spatial
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

/-- Both orders are attached to the same mixed cell. Validity includes endpoint order. -/
theorem evidence {p : ℕ} {x : Point} {v : J p} {f : Pilot.Fn}
    (h : Spatial.Tracks x v f) :
    valid v = true ∧
    Bound v.sz (part false (part true f) x) ∧ Bound v.sz (part true (part false f) x) := by
  have goodCell {a : Compact.Cell p} {y : ℝ} (b : Bound a y) : good a = true := by
    have le : a.lo ≤ a.hi := by exact_mod_cast b.mem.1.trans b.mem.2
    exact Bool.and_eq_true_iff.mpr ⟨b.ok, decide_eq_true le⟩
  refine ⟨?_, h.second true false, h.second false true⟩
  simp only [valid, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨goodCell h.val, goodCell (h.first true)⟩, goodCell (h.first false)⟩,
    goodCell (h.second true true)⟩, goodCell (h.second true false)⟩,
    goodCell (h.second false false)⟩
/-- Throughout `wide`, the 12-place jet encloses the explicit kernel and its first and second spatial derivatives. -/
theorem wideJet {x : Point} (hx : x ∈ wide) :
    Spatial.Tracks x Readout.jet12 Short.explicitK := by
  exact LeafTop.wideKernel hx (facts12 hx)
/-- Throughout `seed`, the 31-place jet encloses the explicit kernel and its first and second spatial derivatives. -/
theorem seedJet {x : Point} (hx : x ∈ seed) :
    Spatial.Tracks x Readout.jet31 Short.explicitK := by
  exact LeafTop.seedKernel hx (facts31 hx)

/-- The three uniform stationary checks with no predecessor hypotheses. -/
theorem domainChecks :
    (∀ x ∈ wide, part false G x < -1/20) ∧
    (∀ x ∈ wide, |M x| < 1/10^10) ∧ ∀ x ∈ seed, |M x| < 1/10^29 := by
  exact LeafTop.domainChecks (fun _ h ↦ facts12 h) (fun _ h ↦ facts31 h)

end Domino.Motif.Eight.JetExpr
