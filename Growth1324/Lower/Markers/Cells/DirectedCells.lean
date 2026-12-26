module

public import Growth1324.Lower.Markers.Branch.UpperEnvelope
public import Growth1324.Lower.Markers.Cells.ResponseEntries

/-! # From a scalar enclosure to directed cells for the promoted response -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Set Spatial
noncomputable section

variable {m : Menu} (f : Frozen m) {p : ℕ} {a b lo hi s : ℝ}

/-- Evaluate with a supplied scalar on the entire tangent. -/
def atAnchor (c r : ℝ) : Packed :=
  let z := axisLine r
  pack (finishV z (weightedB f z) c (weightedF f z))

def promotedTotal (r : ℝ) :=
  tollSum f (fun d u ↦ eventSource true u d r)

theorem promoted_at_anchor :
    promotedTotal f = atAnchor f (betaV f actual.point.2.1) :=
  funext fun r ↦ promoted_weighted f (axisLine r)

theorem packed_affine_mix (one : a+b = 1) (lo hi : ℝ) (base delta : Packed) :
    base + (a*lo + b*hi) • delta =
      a • (base + lo • delta) + b • (base + hi • delta) := by
  have keep : a • base + b • base = base := by rw [← add_smul,one,one_smul]
  rw [smul_add,smul_add,smul_smul,smul_smul,add_smul,
    add_add_add_comm (a • base) _ (b • base) _,keep]

theorem mix_anchor (one : a+b = 1) (lo hi r : ℝ) :
    atAnchor f (a*lo + b*hi) r = a • atAnchor f lo r + b • atAnchor f hi r := by
  dsimp only [atAnchor]
  rw [finishV_split _ _ _ (a*lo + b*hi),finishV_split _ _ _ lo,finishV_split _ _ _ hi]
  exact packed_affine_mix one lo hi _ _

theorem cell_mix {C : Compact.Cell p} {x y : ℝ} (u : Bound C x) (v : Bound C y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (one : a+b = 1) : Bound C (a*x+b*y) := by
  refine ⟨u.ok,?_⟩
  unfold Compact.Cell.Holds
  rw [add_mul,mul_assoc,mul_assoc]
  have lower := add_le_add (mul_le_mul_of_nonneg_left u.mem.1 ha)
    (mul_le_mul_of_nonneg_left v.mem.1 hb)
  have upper := add_le_add (mul_le_mul_of_nonneg_left u.mem.2 ha)
    (mul_le_mul_of_nonneg_left v.mem.2 hb)
  rw [← add_mul,one,one_mul] at lower upper
  exact ⟨lower,upper⟩

theorem feed_mix (A B : ℝ → Packed) (i : Fin 6) (a b : ℝ) :
    feed (fun r ↦ a • A r + b • B r) i =
      fun r ↦ a * feed A i r + b * feed B i r := by
  fin_cases i <;> rfl

theorem feed_slope_mix {A B : ℝ → Packed}
    (l : DifferentiableAt ℝ A actual.marker) (u : DifferentiableAt ℝ B actual.marker)
    (i : Fin 6) (a b : ℝ) :
    deriv (feed (fun r ↦ a • A r + b • B r) i) actual.marker =
      a * deriv (feed A i) actual.marker + b * deriv (feed B i) actual.marker := by
  have dl : DifferentiableAt ℝ (feed A i) actual.marker := coordDiff l i
  have du : DifferentiableAt ℝ (feed B i) actual.marker := coordDiff u i
  rw [feed_mix]
  exact ((dl.hasDerivAt.const_mul a).add (du.hasDerivAt.const_mul b)).deriv

/-- Bounds on both endpoints use the same cells, which can be a common hull. -/
structure AnchorCells (q : Terms p) (c : ℝ) : Prop where
  terms : TermFacts q (atAnchor f c)
  diff : DifferentiableAt ℝ (atAnchor f c) actual.marker

theorem promoted_cells {q : Terms p} (h : betaV f actual.point.2.1 ∈ Icc lo hi)
    (l : AnchorCells f q lo) (u : AnchorCells f q hi) :
    TermFacts q (promotedTotal f) ∧ DifferentiableAt ℝ (promotedTotal f) actual.marker := by
  obtain ⟨x,y,hx,hy,e,eq⟩ := (Convex.mem_Icc (h.1.trans h.2)).mp h
  rw [promoted_at_anchor,← eq,show atAnchor f (x*lo+y*hi) =
    (fun r ↦ x • atAnchor f lo r + y • atAnchor f hi r) from funext (mix_anchor f e lo hi)]
  refine ⟨⟨?_,?_⟩,(l.diff.const_smul x).add (u.diff.const_smul y)⟩
  · intro i
    rw [feed_mix]
    exact cell_mix (l.terms.val i) (u.terms.val i) hx hy e
  intro i
  rw [feed_slope_mix l.diff u.diff i x y]
  exact cell_mix (l.terms.slope i) (u.terms.slope i) hx hy e

/-- No root, candidate anchor or same-slice solve appears in the hypotheses.
The remaining cell obligations concern the two explicit enclosure endpoints. -/
theorem promoted_client {q : Terms 8} {B E : Six} (hs : s ∈ Ioo 0 actual.marker)
    (src : VisibleBox B (weightedB₁ f s actual.point.2.1) E)
    (ends : let t := actual.point.2.1
            let δ := visibleBudget s t E + |siteRatio s t| * (tollMass f * cutRead actual.point 0)
            AnchorCells f q (readBeta s t B - δ) ∧ AnchorCells f q (readBeta s t B + δ)) :
    Bound (contract6 (completed emptyEntry singleEntry lastEntry) q)
      (deriv (fun r ↦ responseMap (axisLine r,promotedTotal f r)) actual.marker) := by
  obtain ⟨h,d⟩ := promoted_cells f (actual_enclosure f hs src).encloses ends.1 ends.2
  exact contractBound completedFactors h d

end
end Domino.Motif.Eight.Trajectory
