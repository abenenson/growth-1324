module

public import Growth1324.Lower.Markers.Cells.SourceCells
public import Growth1324.Lower.Markers.Cells.DirectedCells

/-! # The seen cells feed the bridge's promoted client

`promoted_client` takes an interior marker, a source box and term bounds with differentiability at both anchor endpoints. The
theorems here take the tightened cell instead. They conclude an enclosure of the promoted
term of the response slope only. They do not conclude a sign, an endpoint bound or any
statement about `Small`. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Spatial Set
noncomputable section

variable {m : Menu} (f : Frozen m) {q : ℕ}

/-! ## Differentiability -/

theorem eventDiffDirect (c : Bool) {u : Forest} (hu : u ≠ .nil) (d : ℕ) :
    DifferentiableAt ℝ (eventSource c u d) actual.marker := by
  obtain ⟨_,_,_,_,_,e⟩ := actual.cert.turn.event_pair actual.cert.off c u hu d
  exact e.differentiableAt

theorem promotedTotal_diff : DifferentiableAt ℝ (promotedTotal f) actual.marker := by
  have e : promotedTotal f = fun r ↦ tollSum f (fun d u ↦ eventSource true u d r) := rfl
  rw [e]
  unfold tollSum
  refine DifferentiableAt.fun_sum fun d _ ↦ DifferentiableAt.fun_sum fun a ha ↦ ?_
  exact (eventDiffDirect true (Finset.mem_erase.mp ha).1 d).const_smul ((f.rates d).toll a)

/-- The coefficient of the scalar anchor in `atAnchor`, evaluated along `axisLine`. -/
def gammaLine (r : ℝ) : Packed := gammaV (axisLine r)

end
end Domino.Motif.Eight.Trajectory

namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D : ℝ}

/-- The coefficient line of the promoted total is differentiable at the turn. -/
theorem Turn.gamma_diff (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) :
    DifferentiableAt ℝ (fun x ↦ gammaV (tangent w (T w) (Y w) D x)) w := by
  have t := tracks_flat h.flat
  have piv : (frozenBlock (some 0) (tangent w (T w) (Y w) D w)).Pivots := by
    rw [tangent_center]
    exact o.pivots _
  have nz : (frozenBlock (some 0) (tangent w (T w) (Y w) D w)).divisor w ≠ 0 := by
    rw [tangent_center]
    exact o.divisor _
  have a := (h.block_pair (some 0)).away h.pos piv nz (follows_const zeroSix)
    (tracks_const (1:ℝ))
  have b := a.reroot t (tracks_const (1:ℝ)) h.pos
    (redDiv_ne h.size_pos h.upper o.small h.small)
  have c := (b.cat (h.cost_pair chosen).2.1).plus (follows_const zeroSix)
  obtain ⟨_,_,_,_,_,e⟩ := (a.scale (tracks_const chosen.x)).plus (c.scale t)
  exact e.differentiableAt

end
end Domino.Motif.Eight

namespace Domino.Motif.Eight.Trajectory
open Station Spatial Set
noncomputable section

variable {m : Menu} (f : Frozen m) {q : ℕ}

theorem gammaLine_diff : DifferentiableAt ℝ gammaLine actual.marker :=
  actual.cert.turn.gamma_diff actual.cert.off

/-- The evaluation at `b` differs from the one at `c` by a multiple of one fixed line. -/
theorem atAnchor_shift (b c : ℝ) :
    atAnchor f b = fun r ↦ atAnchor f c r + (b-c) • gammaLine r := by
  funext r
  dsimp only [atAnchor,gammaLine]
  rw [finishV_split _ _ _ b,finishV_split _ _ _ c,sub_smul]
  abel

/-- Differentiable for EVERY scalar, not only at the promoted total. -/
theorem atAnchor_diff (c : ℝ) : DifferentiableAt ℝ (atAnchor f c) actual.marker := by
  have e := atAnchor_shift f c (betaV f actual.point.2.1)
  rw [← promoted_at_anchor f] at e
  rw [e]
  exact (promotedTotal_diff f).fun_add
    (gammaLine_diff.fun_const_smul (c-betaV f actual.point.2.1))

/-- Half of the bridge's `AnchorCells` is automatic. Only the twelve cells remain. -/
theorem anchorCells_of_terms {a : Terms q} {c : ℝ} (h : TermFacts a (atAnchor f c)) :
    AnchorCells f a c := ⟨h,atAnchor_diff f c⟩

/-! ## Endpoint route -/

def tightOf (lo near far : Fin 4 → Compact.Cell (12+q)) : Compact.Cell (12+q) :=
  tightCell (readCell BlockDiv.lowCell lo) (readCell BlockDiv.nearCell near)
    (readCell BlockDiv.farCell far)

def leftEnd (c : Compact.Cell q) : ℝ := (c.lo:ℝ)/((Compact.scale q : ℤ):ℝ)
def rightEnd (c : Compact.Cell q) : ℝ := (c.hi:ℝ)/((Compact.scale q : ℤ):ℝ)

/-- Twelve source cells, then twelve term cells at each rational end of the tight cell. -/
theorem promoted_of_seen {lo near far : Fin 4 → Compact.Cell (12+q)} {a : Terms q}
    (sl : SourceCells f (19/100) lo) (sn : SourceCells f (7/20) near)
    (sf : SourceCells f (487/1000) far)
    (L : TermFacts a (atAnchor f (leftEnd (tightOf lo near far))))
    (U : TermFacts a (atAnchor f (rightEnd (tightOf lo near far)))) :
    TermFacts a (promotedTotal f) ∧ DifferentiableAt ℝ (promotedTotal f) actual.marker :=
  promoted_cells f (tightBound f sl sn sf).interval (anchorCells_of_terms f L)
    (anchorCells_of_terms f U)

/-! ## Line route: the term cells do not depend on the bracket -/

theorem coord_line (P Q : Packed) (b : ℝ) (i : Fin 6) :
    coord6 (P + b • Q) i = coord6 P i + b*coord6 Q i := by
  fin_cases i <;> rfl

theorem feed_anchor (b : ℝ) (i : Fin 6) :
    feed (atAnchor f b) i = fun r ↦ feed (atAnchor f 0) i r + b*feed gammaLine i r := by
  funext r
  have e : atAnchor f b r = atAnchor f 0 r + (b-0) • gammaLine r :=
    congrFun (atAnchor_shift f b 0) r
  rw [sub_zero] at e
  change coord6 (atAnchor f b r) i = coord6 (atAnchor f 0 r) i + b*coord6 (gammaLine r) i
  rw [e,coord_line]

theorem slope_anchor (b : ℝ) (i : Fin 6) :
    deriv (feed (atAnchor f b) i) actual.marker =
      deriv (feed (atAnchor f 0) i) actual.marker +
        b*deriv (feed gammaLine i) actual.marker := by
  have x : HasDerivAt (feed (atAnchor f 0) i)
      (deriv (feed (atAnchor f 0) i) actual.marker) actual.marker :=
    (coordDiff (atAnchor_diff f 0) i).hasDerivAt
  have y : HasDerivAt (feed gammaLine i)
      (deriv (feed gammaLine i) actual.marker) actual.marker :=
    (coordDiff gammaLine_diff i).hasDerivAt
  rw [feed_anchor f b i]
  exact (x.add (y.const_mul b)).deriv

/-- Cells at scalar zero plus the total's cell times the fixed line. -/
def joinTerms (B : Compact.Cell (12+q)) (z g : Terms q) : Terms q :=
  ⟨fun i ↦ z.val i+B*g.val i,fun i ↦ z.slope i+B*g.slope i⟩

theorem promoted_of_line {B : Compact.Cell (12+q)} {z g : Terms q}
    (hb : Bound B (betaV f actual.point.2.1)) (hz : TermFacts z (atAnchor f 0))
    (hg : TermFacts g gammaLine) : TermFacts (joinTerms B z g) (promotedTotal f) := by
  rw [promoted_at_anchor f]
  refine ⟨fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [feed_anchor f (betaV f actual.point.2.1) i]
    exact (hz.val i).add (hb.mul (hg.val i))
  rw [slope_anchor f (betaV f actual.point.2.1) i]
  exact (hz.slope i).add (hb.mul (hg.slope i))

/-! ## The contract. An enclosure, not a sign. -/

/-- Endpoint route, with the bridge's completed factor cells. -/
theorem promoted_slope_of_seen {lo near far : Fin 4 → Compact.Cell (12+8)} {a : Terms 8}
    (sl : SourceCells f (19/100) lo) (sn : SourceCells f (7/20) near)
    (sf : SourceCells f (487/1000) far)
    (L : TermFacts a (atAnchor f (leftEnd (tightOf lo near far))))
    (U : TermFacts a (atAnchor f (rightEnd (tightOf lo near far)))) :
    Bound (contract6 (completed emptyEntry singleEntry lastEntry) a)
      (deriv (fun r ↦ responseMap (axisLine r,promotedTotal f r)) actual.marker) := by
  obtain ⟨h,d⟩ := promoted_of_seen f sl sn sf L U
  exact contractBound completedFactors h d

/-- Line route, with the bridge's completed factor cells. -/
theorem promoted_slope_of_line {lo near far : Fin 4 → Compact.Cell (12+8)} {z g : Terms 8}
    (sl : SourceCells f (19/100) lo) (sn : SourceCells f (7/20) near)
    (sf : SourceCells f (487/1000) far)
    (hz : TermFacts z (atAnchor f 0)) (hg : TermFacts g gammaLine) :
    Bound (contract6 (completed emptyEntry singleEntry lastEntry)
        (joinTerms (tightOf lo near far) z g))
      (deriv (fun r ↦ responseMap (axisLine r,promotedTotal f r)) actual.marker) :=
  contractBound completedFactors (promoted_of_line f (tightBound f sl sn sf) hz hg)
    (promotedTotal_diff f)

end
end Domino.Motif.Eight.Trajectory
