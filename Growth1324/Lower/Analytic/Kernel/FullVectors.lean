module

public import Growth1324.Lower.Analytic.Kernel.FinitePart

/-! # Reconstruct the full unmarked six-vectors from the scalar branch -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


/-- The empty and singleton coordinates are needed by the direct source. -/
def completeW (t e v : ℝ) (Z C : Six) : Six :=
  let j := solveA t e (q0 t e Z C) Z.empty (t*e) (t*(e*Z.single+C.single))
  let k := recovered t e v Z C
  ⟨e,j-t*e,k.val,k.l,k.tree,k.ll⟩

def fullW (x : Point) :=
  completeW x.2.1 (u x.2.1) x.2.2 (lastSix x.1 x.2.1) (wholeSix x.1 x.2.1)

def fullA (x : Point) := restore x.2.1 x.2.2 (fullW x)

def fullQ (x : Point) :=
  let t := x.2.1
  let a := (fullA x).cat (lastSix x.1 t)
  let b := a.plus (wholeSix x.1 t)
  ((fullW x).scale chosen.x).plus (Six.withStart (1-chosen.x) t b)

theorem Variation.unmarked {s t a b : ℝ} {Z C B A W Q dA dW dQ : Six}
    (h : Variation s t Z C B A W Q dA dW dQ a b) :
    W = completeW t A.empty A.val Z C := by
  have w := congrArg Six.single h.blue
  have q := congrArg Six.single h.child
  have v := congrArg Six.val h.blue
  simp only [qStep,Six.scale,Six.withStart,Six.cat,Six.plus] at w q v
  have j := (solve_pair (a := A.single) (y := Q.single)
    (r := t*A.empty) (u := t*(A.empty*Z.single+C.single)) h.denoms.1
    (by linear_combination h.red.single + w - t*h.red.empty)
    (by linear_combination q)).1
  have e := h.empty.value
  have f := h.value.value
  have l := h.last.value
  have u := h.tree.value
  have d := h.two.value
  simp only [zero_mul,add_zero,offset_zero] at e f l u d
  change q0 t A.empty Z C = Q.empty at e
  change W = ⟨A.empty,solveA t A.empty (q0 t A.empty Z C) Z.empty (t*A.empty)
    (t*(A.empty*Z.single+C.single))-t*A.empty,
    1+t*(A.val*simpleQ t A.val Z.val C.val),aL t A.empty A.val Z C - t*A.val,
    aTree t A.empty A.val Z C - t*chosen.y*aL t A.empty A.val Z C,
    aTwo t A.empty A.val Z C - t*aL t A.empty A.val Z C⟩
  rw [e, ← j, f, l, u, d, h.red.tree, h.red.two, h.red.single, h.red.empty, h.red.last]
  simp only [add_sub_cancel_right, ← v]

theorem fullQ_eq {t : ℝ} {Z C A W Q : Six}
    (hw : W = Six.withStart 1 t (A.cat Q)) (hq : Q = qStep t A Q Z C) :
    Q = (W.scale chosen.x).plus (Six.withStart (1-chosen.x) t ((A.cat Z).plus C)) := by
  rw [hw]
  refine hq.trans ?_
  simp only [qStep,Six.withStart,Six.plus,Six.scale,Six.cat,Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

variable {T Y : ℝ → ℝ} {x s w : ℝ}
/-- Under the interior, size and safety bounds below, `fullW`, `fullA` and `fullQ` give all three unmarked vectors at the actual series value. -/
theorem Regular.full (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : 0 < s) (le : s ≤ x) (sm : s ≤ 1) (hi : T x < 1/5)
    (safe : safeAt s (T x) (localValue s (T x))) :
    six blueCount (fun _ ↦ 1) s (T x) = fullW (s,T x,localValue s (T x)) ∧
    six allCount (fun _ ↦ 1) s (T x) = fullA (s,T x,localValue s (T x)) ∧
    six blueCount chosen.blue s (T x) = fullQ (s,T x,localValue s (T x)) := by
  have e := h.empty_value hx hi.le s
  have v := h.six_site weight_one hx hs.le le
  rw [← local_series] at v
  have r := h.red weight_one hx hs le
  have k := h.blue hx hs.le le
  have j := h.weighted_list hx hs le sm hi
  let z : Six := ⟨0,0,0,0,0,0⟩
  have a : Variation s (T x) (lastSix s (T x)) (wholeSix s (T x)) z _ _ _ z z z _ 0 :=
    ⟨by rw [e,v]; exact safe,r,k,j,
      by constructor <;> simp [z,J],
      by simp [z,markedW,Six.withStart,Six.plus,Six.cat],
      by simp [z,markedQ,Six.withStart,Six.plus,Six.cat,Six.scale]⟩
  have g := a.unmarked
  rw [e,v] at g
  have l := r.restore_eq
  rw [v,g] at l
  have q := fullQ_eq k j
  rw [l,g] at q
  exact ⟨g,l,q⟩

theorem complete_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {t e v : E → ℝ} {Z C : E → Six}
    (ht : ContDiffAt ℝ 2 t x) (he : ContDiffAt ℝ 2 e x) (hv : ContDiffAt ℝ 2 v x)
    (l : SmoothSix x Z) (w : SmoothSix x C) (safe : Safe (t x) (e x) (v x) (Z x) (C x)) :
    SmoothSix x (fun y ↦ completeW (t y) (e y) (v y) (Z y) (C y)) := by
  have q := simpleQ_smooth ht he l.empty w.empty safe.1
  have j := solveA_smooth ht he q l.empty safe.2.2.1 (ht.mul he)
    (ht.mul ((he.mul l.single).add w.single))
  have k := (recovered_smooth ht he hv l w safe).1
  exact ⟨he,j.sub (ht.mul he),k.val,k.l,k.tree,k.ll⟩
/-- Under the stated marker, size and safety bounds, each coordinate of the three reconstructed vectors is twice continuously differentiable. -/
theorem full_smooth {z : Point} (sm : z.1 ≤ 1) (lo : 0 ≤ z.2.1) (hi : z.2.1 ≤ 1/5)
    (safe : safeAt z.1 z.2.1 z.2.2) :
    SmoothSix z fullW ∧ SmoothSix z fullA ∧ SmoothSix z fullQ := by
  have s : ContDiffAt ℝ 3 (fun y : Point ↦ y.1) z := contDiffAt_fst
  have t : ContDiffAt ℝ 3 (fun y : Point ↦ y.2.1) z := contDiffAt_snd.fst
  have m : ContDiffAt ℝ 2 (fun y : Point ↦ y.2.1) z := t.of_le (by norm_num)
  have v : ContDiffAt ℝ 2 (fun y : Point ↦ y.2.2) z := contDiffAt_snd.snd
  obtain ⟨l,w⟩ := source_smooth s t sm lo hi
  have g := complete_smooth m ((u_smooth t lo hi).of_le (by norm_num)) v l w safe
  have a := g.restore m v
  exact ⟨g,a,(g.scale contDiffAt_const).plus (((a.cat l).plus w).withStart m _)⟩

end
end Domino.Motif.Eight
