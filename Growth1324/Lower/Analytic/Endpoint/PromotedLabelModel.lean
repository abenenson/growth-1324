module

public import Growth1324.Lower.Analytic.Endpoint.ExactLabelModel

/-! # Recursive first-order models for promoted sibling labels -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


open Checker.Direct.Cuts

def frozenVector (z : Point) (k : Option ℕ) (a c : Forest) :=
  let u := node c a
  let p := (exactModel z k a).A
  let l := p.cat (lastLocal (lastPrices (uEvent false c)) z.1 z.2.1)
  let m := sumSix (splits u).toFinset fun q ↦
    (exactModel z k q.2).A.cat (lastLocal (lastPrices (uEvent true q.1)) z.1 z.2.1)
  (l.plus m).plus (wholeLocal (wholePrices (labelObs k true u)) z.1 z.2.1)

def frozenSource (z : Point) (k : Option ℕ) (a c : Forest) (get : Forest → Six) :=
  let u := node c a
  let r := feedbackBlock k z.1 z.2.1
  let m := sumSix (otherCuts k u) fun q ↦ (exactModel z k q.2).A.cat (get q.1)
  ((exactModel z k u).W.plus (m.scale z.2.1)).plus
    (r.cat ((frozenVector z k a c).scale z.2.1))

def promoteModel (z : Point) (k : Option ℕ) (a c : Forest) (get : Forest → Six) :=
  let b := anchored k true (node c a) z.2.1
  let W := away (frozenBlock k z) z.1 b (frozenSource z k a c get)
  let A := reroot z.1 z.2.1 b W
  (W.scale chosen.x).plus
    (((A.cat (lastSix z.1 z.2.1)).plus (frozenVector z k a c)).scale z.2.1)

/-- At most one recursive call level per vertex. -/
def promotedU (z : Point) : ℕ → Forest → Six
  | 0, _ => zeroSix
  | _+1, nil => zeroSix
  | n+1, node c a => promoteModel z none a c (promotedU z n)

def promotedV (z : Point) (d : ℕ) : Forest → Six
  | nil => zeroSix
  | node c a => promoteModel z (some d) a c (promotedU z (nodes (node c a)))

variable {T Y : ℝ → ℝ} {w D : ℝ}

theorem Turn.vector_pair (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (k : Option ℕ) (a c : Forest) :
    Follows w (fun x ↦ knownVector k a c x (T x))
      (fun x ↦ frozenVector (tangent w (T w) (Y w) D x) k a c) := by
  have l := (h.exact_model o k a).1.cat (h.cost_pair (lastPrices (uEvent false c))).2.1
  have g := (h.cost_pair (wholePrices (labelObs k true (node c a)))).2.2
  refine (l.plus (follows_sum ?_)).plus g
  intro p _
  exact (h.exact_model o k p.2).1.cat (h.cost_pair (lastPrices (uEvent true p.1))).2.1

theorem Turn.source_pair (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (k : Option ℕ) (a c : Forest) {get : ℝ → Forest → Six}
    (hg : ∀ p ∈ otherCuts k (node c a),
      Follows w (fun x ↦ stateK none true p.1 x (T x)) (fun x ↦ get x p.1)) :
    Follows w (fun x ↦ sourceVector k a c x (T x))
      (fun x ↦ frozenSource (tangent w (T w) (Y w) D x) k a c (get x)) := by
  have t := tracks_flat h.flat
  have v := (h.exact_model o k (node c a)).2.1
  have r := (h.feedback_pair k).cat ((h.vector_pair o k a c).scale t)
  refine (v.plus ((follows_sum ?_).scale t)).plus r
  intro p hp
  exact (h.exact_model o k p.2).1.cat (hg p hp)

theorem Turn.promote_model (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (k : Option ℕ) (a c : Forest) {get : ℝ → Forest → Six}
    (hg : ∀ p ∈ otherCuts k (node c a),
      Follows w (fun x ↦ stateK none true p.1 x (T x)) (fun x ↦ get x p.1)) :
    Follows w (fun x ↦ stateK k true (node c a) x (T x))
      (fun x ↦ promoteModel (tangent w (T w) (Y w) D x) k a c (get x)) := by
  let z := tangent w (T w) (Y w) D
  let W (x : ℝ) := away (frozenBlock k (z x)) x (anchored k true (node c a) (T w))
    (frozenSource (z x) k a c (get x))
  let A (x : ℝ) := reroot x (T w) (anchored k true (node c a) (T w)) (W x)
  have t := tracks_flat h.flat
  have b := h.anchor_pair k true (node c a)
  have j := h.block_pair k
  have p : (frozenBlock k (z w)).Pivots := by
    unfold z
    rw [tangent_center]
    exact o.pivots k
  have n : (frozenBlock k (z w)).divisor w ≠ 0 := by
    unfold z
    rw [tangent_center]
    exact o.divisor k
  have l : Follows w (fun x ↦ stateW k true (node c a) x (T x)) W := by
    refine (j.away h.pos p n (h.source_pair o k a c hg) b).congr ?_
    filter_upwards [h.near,j.pivots p,(j.divisor h.pos p).ne n] with x hx q e
    exact h.regular.away hx.1 hx.1.1 le_rfl (hx.1.2.le.trans h.small) hx.2.1 k a c q e
  have r : Follows w (fun x ↦ stateA k true (node c a) x (T x)) A := by
    have e := redDiv_ne h.size_pos h.upper o.small h.small
    refine (l.reroot t b h.pos e).congr ?_
    filter_upwards [h.near,(t.red h.pos).ne e] with x hx g
    exact h.regular.reroot hx.1 hx.1.1 le_rfl g k true (node c a)
  have v := (r.cat (h.cost_pair chosen).2.1).plus (h.vector_pair o k a c)
  refine ((l.scale (tracks_const chosen.x)).plus (v.scale t)).congr ?_
  filter_upwards [h.near] with x hx
  exact h.regular.promoted_parent hx.1 hx.1.1 le_rfl (hx.1.2.le.trans h.small) hx.2.1 k a c

theorem Turn.promoted_u (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (n : ℕ) (u : Forest) (hu : nodes u ≤ n) :
    Follows w (fun x ↦ stateK none true u x (T x))
      (fun x ↦ promotedU (tangent w (T w) (Y w) D x) n u) := by
  induction n generalizing u with
  | zero =>
    cases u with
    | nil =>
      simp only [empty_promoted,promotedU]
      exact follows_const _
    | node c a => simp [nodes] at hu
  | succ n ih =>
    cases u with
    | nil =>
      simp only [empty_promoted,promotedU]
      exact follows_const _
    | node c a =>
      simp only [promotedU]
      refine h.promote_model o none a c ?_
      intro p hp
      have e := other_smaller hp
      exact ih p.1 (by omega)

theorem Turn.promoted_v (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (d : ℕ) (u : Forest) (hu : u ≠ nil) :
    Follows w (fun x ↦ stateK (some d) true u x (T x))
      (fun x ↦ promotedV (tangent w (T w) (Y w) D x) d u) := by
  cases u with
  | nil => contradiction
  | node c a =>
    simp only [promotedV]
    refine h.promote_model o (some d) a c ?_
    intro p hp
    have e := (split_iff (node c a) p.1 p.2).mp (List.mem_toFinset.mp hp)
    have l := congrArg nodes e
    rw [nodes_join] at l
    exact h.promoted_u o _ _ (by omega)

end
end Domino.Motif.Eight
