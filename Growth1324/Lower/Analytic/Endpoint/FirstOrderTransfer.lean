module

public import Growth1324.Lower.Analytic.Endpoint.FrozenComparison

/-! # First-order evaluation of an off-site transfer -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


structure BlockPair (w : ℝ) (M N : ℝ → Block) : Prop where
  size : Tracks w (fun x ↦ (M x).t) (fun x ↦ (N x).t)
  q : Follows w (fun x ↦ (M x).Q) (fun x ↦ (N x).Q)
  r : Follows w (fun x ↦ (M x).R) (fun x ↦ (N x).R)
  z : Follows w (fun x ↦ (M x).Z) (fun x ↦ (N x).Z)

variable {w : ℝ} {M N : ℝ → Block} {r u : ℝ → ℝ} {A B : ℝ → Six}

theorem BlockPair.den (h : BlockPair w M N) (a : Tracks w r u) :
    Tracks w (fun x ↦ (M x).den (r x)) (fun x ↦ (N x).den (u x)) := by
  exact ((tracks_const 1).sub h.q.empty).sub (a.mul ((tracks_const chosen.x).add h.z.empty))

theorem BlockPair.valDen (h : BlockPair w M N) :
    Tracks w (fun x ↦ (M x).valDen) (fun x ↦ (N x).valDen) := by
  exact (tracks_const 1).sub (h.r.val.mul (tracks_const chosen.x))

theorem BlockPair.pivots (h : BlockPair w M N) (p : (N w).Pivots) :
    ∀ᶠ x in 𝓝[<] w, (M x).Pivots := by
  exact ((h.den h.r.empty).ne p.1).and ((h.valDen.ne p.2.1).and ((h.den h.r.val).ne p.2.2))

theorem BlockPair.coeff (h : BlockPair w M N) {f : Six → ℝ}
    (q : Tracks w (fun x ↦ f (M x).Q) (fun x ↦ f (N x).Q))
    (z : Tracks w (fun x ↦ f (M x).Z) (fun x ↦ f (N x).Z)) :
    Tracks w (fun x ↦ (M x).coeff f) (fun x ↦ (N x).coeff f) := by
  exact q.add (h.r.val.mul z)

theorem BlockPair.solve (h : BlockPair w M N) (p : (N w).Pivots)
    (a : Follows w A B) (v : Tracks w r u) :
    Follows w (fun x ↦ (M x).solve (A x) (r x)) (fun x ↦ (N x).solve (B x) (u x)) := by
  have g := h.den h.r.empty
  have d := h.den h.r.val
  have e := a.empty.div g p.1
  have k := ((tracks_const chosen.x).add h.z.empty).mul e
  have j := ((((a.single.add ((h.size.mul e).mul h.q.empty)).add (e.mul h.q.single)).add
    (h.r.empty.mul ((e.mul h.z.single).add ((h.size.mul e).mul h.z.empty)))).add
    (h.r.single.mul k)).div g p.1
  have b := (((tracks_const chosen.x).mul j).add (e.mul h.z.single)).add
    ((j.add (h.size.mul e)).mul h.z.empty)
  have c := h.coeff (f := Six.empty) h.q.empty h.z.empty
  have l := (((a.l.add (h.r.l.mul k)).add ((h.size.mul v).mul c)).add
    (v.mul (h.coeff (f := Six.l) h.q.l h.z.l))).div d p.2.2
  have y := l.add (h.size.mul v)
  refine follows_mk e j ?_ l ?_ ?_
  · exact (a.val.add (v.mul (h.coeff h.q.val h.z.val))).div h.valDen p.2.1
  · exact (((a.tree.add (h.r.tree.mul k)).add
      (((h.size.mul (tracks_const chosen.y)).mul y).mul c)).add
      (v.mul (h.coeff h.q.tree h.z.tree))).div d p.2.2
  exact (((((a.ll.add (h.r.ll.mul k)).add (h.r.l.mul b)).add
    ((h.size.mul y).mul c)).add (y.mul (h.coeff h.q.single h.z.single))).add
    (v.mul (h.coeff h.q.ll h.z.ll))).div d p.2.2

theorem BlockPair.divisor (h : BlockPair w M N) (hw : 0 < w) (p : (N w).Pivots) :
    Tracks w (fun x ↦ (M x).divisor x) (fun x ↦ (N x).divisor x) := by
  exact (h.size.red hw).sub ((h.solve p (follows_const zeroSix) (tracks_const 1)).linear h.size)

theorem BlockPair.away (h : BlockPair w M N) (hw : 0 < w) (p : (N w).Pivots)
    (nz : (N w).divisor w ≠ 0) (a : Follows w A B) (v : Tracks w r u) :
    Follows w (fun x ↦ Eight.away (M x) x (r x) (A x))
      (fun x ↦ Eight.away (N x) x (u x) (B x)) := by
  have j := (h.solve p a (tracks_const 0)).linear h.size
  exact h.solve p a ((j.sub ((h.size.cs hw).mul v)).div (h.divisor hw p) nz)

/-- Affine line tangent to the turn, with the size weight held fixed. -/
def tangent (w t y D x : ℝ) : Point := (x,t,y+(x-w)*D)

def frozenBlock (k : Option ℕ) (z : Point) : Block :=
  ⟨z.2.1,(fullQ z).scale z.2.1,feedbackBlock k z.1 z.2.1,(lastSix z.1 z.2.1).scale z.2.1⟩

/-- Require `p t < w` as well as valid pivots and nonzero divisors at the endpoint for every block. -/
structure OffSite (w t y : ℝ) : Prop where
  small : p t < w
  pivots : ∀ k, (frozenBlock k (w,t,y)).Pivots
  divisor : ∀ k, (frozenBlock k (w,t,y)).divisor w ≠ 0

variable {T Y : ℝ → ℝ} {D : ℝ}

theorem tangent_center (w t y D : ℝ) : tangent w t y D w = (w,t,y) := by
  simp [tangent]

theorem Turn.tracks (h : Turn T Y w D) :
    Tracks w (fun x ↦ (x,T x,Y x)) (tangent w (T w) (Y w) D) := by
  have j := hasDerivAt_id' w
  have k : HasDerivAt (tangent w (T w) (Y w) D) (1,0,D) w := by
    have v := (((j.sub_const w).mul_const D).const_add (Y w))
    rw [one_mul] at v
    exact j.prodMk ((hasDerivAt_const w _).prodMk v)
  exact ⟨_,_,EventuallyEq.rfl,(tangent_center _ _ _ _).symm,h.lift,k⟩

theorem Turn.track_six (h : Turn T Y w D) {F : Point → Six}
    (a : SmoothSix (w,T w,Y w) F) :
    Follows w (fun x ↦ F (x,T x,Y x)) (fun x ↦ F (tangent w (T w) (Y w) D x)) := by
  apply h.tracks.map (P := fun z ↦ pack (F z))
  rw [tangent_center]
  exact a.pack.differentiableAt (by norm_num)

theorem Turn.full_pair (h : Turn T Y w D) :
    let z := tangent w (T w) (Y w) D
    Follows w (fun x ↦ six allCount (fun _ ↦ 1) x (T x)) (fun x ↦ fullA (z x)) ∧
    Follows w (fun x ↦ six blueCount chosen.blue x (T x)) (fun x ↦ fullQ (z x)) := by
  obtain ⟨_,a,q⟩ := full_smooth (z := (w,T w,Y w)) h.small h.size_pos.le h.upper h.safe
  have e : ∀ᶠ x in 𝓝[<] w, six allCount (fun _ ↦ 1) x (T x) = fullA (x,T x,Y x) ∧
      six blueCount chosen.blue x (T x) = fullQ (x,T x,Y x) := by
    filter_upwards [h.near] with x hx
    obtain ⟨b,t,n⟩ := hx
    rw [← h.regular.local_eq b] at n
    rw [← h.regular.local_eq b]
    exact (h.regular.full b b.1 le_rfl (b.2.le.trans h.small) t n).2
  exact ⟨(h.track_six a).congr (e.mono fun _ u ↦ u.1),
    (h.track_six q).congr (e.mono fun _ u ↦ u.2)⟩

theorem Turn.cost_pair (h : Turn T Y w D) (p : Weights) :
    Follows w (fun x ↦ pureSix x (T x)) (fun x ↦ pureSix x (T w)) ∧
    Follows w (fun x ↦ lastLocal p x (T x)) (fun x ↦ lastLocal p x (T w)) ∧
    Follows w (fun x ↦ wholeLocal p x (T x)) (fun x ↦ wholeLocal p x (T w)) := by
  let z : Point := (w,T w,Y w)
  have s : ContDiffAt ℝ 3 (fun y : Point ↦ y.1) z := contDiffAt_fst
  have t : ContDiffAt ℝ 3 (fun y : Point ↦ y.2.1) z := contDiffAt_snd.fst
  have m : ContDiffAt ℝ 2 (fun y : Point ↦ y.2.1) z := t.of_le (by norm_num)
  have j := pure_smooth s t h.small h.size_pos.le h.upper
  have a := smooth_unit.restore m (j.of_le (by norm_num))
  have b := a.scale m
  have c := b.restore m (m.mul (cut_smooth s t h.small h.size_pos.le h.upper))
  have d := ((a.cat b).scale (contDiffAt_const (c := chosen.y))).withStart m 0
  have l : SmoothSix z (fun y ↦ lastLocal p y.1 y.2.1) :=
    (((smooth_unit.scale contDiffAt_const).plus (b.scale contDiffAt_const)).plus
      (d.scale contDiffAt_const)).plus ((c.scale m).scale contDiffAt_const)
  have u : SmoothSix z (fun y ↦ wholeLocal p y.1 y.2.1) :=
    (a.cat ((smooth_unit.scale contDiffAt_const).plus (b.scale contDiffAt_const))).plus
      (c.cat (smooth_unit.scale contDiffAt_const))
  exact ⟨h.track_six a,h.track_six l,h.track_six u⟩

theorem Turn.feedback_pair (h : Turn T Y w D) (k : Option ℕ) :
    Follows w (fun x ↦ feedbackBlock k x (T x)) (fun x ↦ feedbackBlock k x (T w)) := by
  cases k with
  | none => exact (h.cost_pair chosen).1.scale (tracks_flat h.flat)
  | some _ => exact follows_const _

theorem Turn.block_pair (h : Turn T Y w D) (k : Option ℕ) :
    BlockPair w (fun x ↦ siteBlock k (T x) x)
      (fun x ↦ frozenBlock k (tangent w (T w) (Y w) D x)) := by
  have t := tracks_flat h.flat
  exact ⟨t,h.full_pair.2.scale t,h.feedback_pair k,(h.cost_pair chosen).2.1.scale t⟩

theorem Turn.anchor_pair (h : Turn T Y w D) (k : Option ℕ) (c : Bool) (u : Forest) :
    Tracks w (fun x ↦ anchored k c u (T x)) (fun _ ↦ anchored k c u (T w)) := by
  exact tracks_flat (h.flat_anchor k c u)

end
end Domino.Motif.Eight
