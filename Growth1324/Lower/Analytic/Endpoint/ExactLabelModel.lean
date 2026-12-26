module

public import Growth1324.Lower.Analytic.Endpoint.FirstOrderTransfer

/-! # Frozen first-order models for exact sibling events -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


structure Triple where
  A : Six
  W : Six
  K : Six

/-- The anchor is evaluated at the fixed size coordinate of z. -/
def bundle (z : Point) (k : Option ℕ) (u : Forest) (W E : Six) : Triple :=
  ⟨reroot z.1 z.2.1 (anchored k false u z.2.1) W,W,
    (W.scale chosen.x).plus (E.scale z.2.1)⟩

def stepModel (z : Point) (d : ℕ) (Q : Six) :=
  bundle z (some d) nil (((fullA z).cat Q).scale z.2.1)
    (beginning d z.1 z.2.1 (fullA z))

def depthModel (z : Point) : ℕ → Triple
  | 0 => stepModel z 0 (fullQ z)
  | d+1 => stepModel z (d+1) (depthModel z d).K

def exactModel (z : Point) (k : Option ℕ) : Forest → Triple
  | nil => match k with
    | none => ⟨pureSix z.1 z.2.1,unitSix,unitSix⟩
    | some d => depthModel z d
  | node c a =>
    let p := (exactModel z k a).A
    let q := (exactModel z none c).K
    let e := (p.cat (lastLocal (lastPrices (uEvent false c)) z.1 z.2.1)).plus
      (wholeLocal (wholePrices (labelObs k false (node c a))) z.1 z.2.1)
    bundle z k (node c a) ((p.cat q).scale z.2.1) e

variable {T Y : ℝ → ℝ} {w D : ℝ} {k : Option ℕ} {u : Forest}
  {B E F : ℝ → Six}

def Models (w : ℝ) (T : ℝ → ℝ) (k : Option ℕ) (u : Forest) (F : ℝ → Triple) :=
  Follows w (fun x ↦ stateA k false u x (T x)) (fun x ↦ (F x).A) ∧
  Follows w (fun x ↦ stateW k false u x (T x)) (fun x ↦ (F x).W) ∧
  Follows w (fun x ↦ stateK k false u x (T x)) (fun x ↦ (F x).K)

theorem scale_eq (V : Six) (t : ℝ) : Six.withStart 0 t V = V.scale t := by
  simp [Six.withStart,Six.scale]

theorem Turn.bundle (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (p : Follows w (fun x ↦ stateW k false u x (T x)) B)
    (q : Follows w E F)
    (j : ∀ᶠ x in 𝓝[<] w, stateK k false u x (T x) =
      ((stateW k false u x (T x)).scale chosen.x).plus ((E x).scale (T x))) :
    Models w T k u (fun x ↦ Eight.bundle (tangent w (T w) (Y w) D x) k u (B x) (F x)) := by
  have t := tracks_flat h.flat
  have nz := redDiv_ne h.size_pos h.upper o.small h.small
  refine ⟨(p.reroot t (h.anchor_pair k false u) h.pos nz).congr ?_,p,
    ((p.scale (tracks_const chosen.x)).plus (q.scale t)).congr j⟩
  filter_upwards [h.near,(t.red h.pos).ne nz] with x a n
  exact h.regular.reroot a.1 a.1.1 le_rfl n k false u

theorem Turn.depth_step (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (d : ℕ)
    (q : Follows w (fun x ↦ six blueCount (priced (gate d)) x (T x)) B) :
    Models w T (some d) nil
      (fun x ↦ stepModel (tangent w (T w) (Y w) D x) d (B x)) := by
  have a := h.full_pair.1
  have l := (h.cost_pair (lastPrices (gate d))).2.1
  have r := (h.cost_pair (wholePrices (labelObs (some d) false nil))).2.2
  refine h.bundle o (((a.cat q).scale (tracks_flat h.flat)).congr ?_) ((a.cat l).plus r) ?_
  · filter_upwards [h.near] with x u
    rw [h.regular.initial_state u.1 u.1.1.le le_rfl,scale_eq]
  filter_upwards [h.near] with x u
  exact h.regular.initial_parent u.1 u.1.1 le_rfl (u.1.2.le.trans h.small) u.2.1 d

theorem Turn.depth (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (d : ℕ) :
    Models w T (some d) nil (fun x ↦ depthModel (tangent w (T w) (Y w) D x) d) := by
  induction d with
  | zero =>
    apply h.depth_step o 0
    rw [gate_zero]
    have e : priced (fun _ ↦ 1) = chosen.blue := by funext a; simp [priced]
    rw [e]
    exact h.full_pair.2
  | succ d ih =>
    apply h.depth_step o (d+1)
    rw [gate_step]
    exact ih.2.2

theorem Turn.blank (h : Turn T Y w D) :
    Models w T none nil (fun x ↦ exactModel (tangent w (T w) (Y w) D x) none nil) := by
  have e : priced (iso nil) = iso nil := by
    funext a
    by_cases k : a = nil
    · subst a
      simp [priced,blue,Weights.price,Forest.mirror]
    simp [priced,iso,k]
  simp only [Models,stateA,stateW,stateK,nil_test,e,blank_six,exactModel,tangent]
  refine ⟨(h.cost_pair chosen).1.congr ?_,follows_const _,follows_const _⟩
  filter_upwards [h.near] with x u
  exact (h.regular.small_shapes u.1 u.1.1 le_rfl (u.1.2.le.trans h.small) u.2.1).1

theorem Turn.exact_model (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (k : Option ℕ) (u : Forest) :
    Models w T k u (fun x ↦ exactModel (tangent w (T w) (Y w) D x) k u) := by
  induction u generalizing k with
  | nil =>
    cases k with
    | none => exact h.blank
    | some d => exact h.depth o d
  | node c a ic ia =>
    have v := (ia k).1
    have q := (ic none).2.2
    have l := (h.cost_pair (lastPrices (uEvent false c))).2.1
    have u := (h.cost_pair (wholePrices (labelObs k false (node c a)))).2.2
    simp only [exactModel]
    refine h.bundle o (((v.cat q).scale (tracks_flat h.flat)).congr ?_) ((v.cat l).plus u) ?_
    · filter_upwards [h.near] with x t
      rw [h.regular.exact_state t.1 t.1.1.le le_rfl,scale_eq]
    filter_upwards [h.near] with x t
    exact h.regular.exact_parent t.1 t.1.1 le_rfl (t.1.2.le.trans h.small) t.2.1 k a c

end
end Domino.Motif.Eight
