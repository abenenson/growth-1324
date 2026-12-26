module

public import Growth1324.Lower.Analytic.Kernel.FirstVariation

/-! # Recover the first variation in the four coordinates used by the kernel -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

def q0 (t e : ℝ) (Z C : Six) := simpleQ t e Z.empty C.empty

def q1 (t e : ℝ) (Z C : Six) :=
  solveQ t e (q0 t e Z C) Z.empty (t*e) (t*(e*Z.single+C.single))

def aL (t e v : ℝ) (Z C : Six) :=
  solveA t v (q0 t e Z C) Z.empty (t*v) (t*(v*Z.l+C.l))

def aTree (t e v : ℝ) (Z C : Six) :=
  solveA t v (q0 t e Z C) Z.empty (t*chosen.y*aL t e v Z C) (t*(v*Z.tree+C.tree))

def aTwo (t e v : ℝ) (Z C : Six) :=
  let l := aL t e v Z C
  let j := q1 t e Z C
  solveA t v (q0 t e Z C) Z.empty (t*l*j + t*l)
    (t*(l*(chosen.x*j+Z.single)+v*Z.ll+C.ll))

variable {s t a b : ℝ} {Z C B A W Q dA dW dQ : Six}
  (h : Variation s t Z C B A W Q dA dW dQ a b)

include h

theorem Variation.single :
    Jet (fun r ↦ q1 t (A.empty+r*dA.empty) Z (offset C B r))
      Q.single dQ.single := by
  have w := congrArg Six.single h.blue
  have q := congrArg Six.single h.child
  have i := congrArg Six.single h.dBlue
  have j := congrArg Six.single h.dChild
  simp only [qStep,markedW,markedQ,Six.scale,Six.withStart,Six.cat,Six.plus] at w q i j
  refine (Jet.pair (m := A.single) (dm := dA.single) (jet_line A.empty dA.empty) h.empty
      ((jet_line A.empty dA.empty).scale t)
      ((((jet_line A.empty dA.empty).mul (jet_const Z.single)).add
        (jet_line C.single B.single)).scale t)
      h.denoms.1 ?_ ?_ ?_ ?_).2
  · linear_combination h.red.single + w - t*h.red.empty
  · linear_combination q
  · linear_combination h.dRed.single + i - t*h.dRed.empty
  linear_combination j

theorem Variation.last :
    Jet (fun r ↦ aL t (A.empty+r*dA.empty) (A.val+r*dA.val) Z (offset C B r))
      A.l dA.l := by
  have w := congrArg Six.l h.blue
  have q := congrArg Six.l h.child
  have i := congrArg Six.l h.dBlue
  have j := congrArg Six.l h.dChild
  simp only [qStep,markedW,markedQ,Six.scale,Six.withStart,Six.cat,Six.plus] at w q i j
  refine (Jet.pair (n := Q.l) (dn := dQ.l) (jet_line A.val dA.val) h.empty
      ((jet_line A.val dA.val).scale t)
      ((((jet_line A.val dA.val).mul (jet_const Z.l)).add
        (jet_line C.l B.l)).scale t)
      h.denoms.2 ?_ ?_ ?_ ?_).1
  · linear_combination h.red.last + w
  · linear_combination q
  · linear_combination h.dRed.last + i
  linear_combination j

theorem Variation.tree :
    Jet (fun r ↦ aTree t (A.empty+r*dA.empty) (A.val+r*dA.val) Z (offset C B r))
      A.tree dA.tree := by
  have w := congrArg Six.tree h.blue
  have q := congrArg Six.tree h.child
  have i := congrArg Six.tree h.dBlue
  have j := congrArg Six.tree h.dChild
  simp only [qStep,markedW,markedQ,Six.scale,Six.withStart,Six.cat,Six.plus] at w q i j
  refine (Jet.pair (n := Q.tree) (dn := dQ.tree) (jet_line A.val dA.val) h.empty
      (h.last.scale (t*chosen.y))
      ((((jet_line A.val dA.val).mul (jet_const Z.tree)).add
        (jet_line C.tree B.tree)).scale t)
      h.denoms.2 ?_ ?_ ?_ ?_).1
  · linear_combination h.red.tree + w
  · linear_combination q
  · linear_combination h.dRed.tree + i
  linear_combination j

theorem Variation.two :
    Jet (fun r ↦ aTwo t (A.empty+r*dA.empty) (A.val+r*dA.val) Z (offset C B r))
      A.ll dA.ll := by
  have w := congrArg Six.ll h.blue
  have q := congrArg Six.ll h.child
  have i := congrArg Six.ll h.dBlue
  have j := congrArg Six.ll h.dChild
  simp only [qStep,markedW,markedQ,Six.scale,Six.withStart,Six.cat,Six.plus] at w q i j
  refine (Jet.pair (n := Q.ll) (dn := dQ.ll) (jet_line A.val dA.val) h.empty
      (((h.last.scale t).mul h.single).add (h.last.scale t))
      ((((h.last.mul ((h.single.scale chosen.x).add (jet_const Z.single))).add
        ((jet_line A.val dA.val).mul (jet_const Z.ll))).add (jet_line C.ll B.ll)).scale t)
      h.denoms.2 ?_ ?_ ?_ ?_).1
  · linear_combination h.red.two + w
  · linear_combination q
  · linear_combination h.dRed.two + i
  linear_combination j

/-- Two independent displacements at fixed marker and size. The first changes
the scalar value, the second introduces the direct signed source. -/
def kick (s t e v : ℝ) (Z C B : Six) (de : ℝ) (z : ℝ × ℝ) :=
  chosen.J s t (recovered t (e+z.2*de) (v+z.1) Z (offset C B z.2)) -
    chosen.H s t * (v+z.1)

theorem Variation.kick :
    HasDerivAt (fun r ↦ Eight.kick s t A.empty A.val Z C B dA.empty (r*dA.val,r))
      (chosen.J s t dW - chosen.H s t*dA.val) 0 := by
  have v := ((jet_line A.val dA.val).mul h.value).scale t
  have l := h.last.sub ((jet_line A.val dA.val).scale t)
  have u := h.tree.sub (h.last.scale (t*chosen.y))
  have d := h.two.sub (h.last.scale t)
  have k := (((((jet_const 1).add v).add (l.scale (chosen.dl s t))).add
    (u.scale (chosen.dt s t))).add (d.scale (chosen.dll s t))).sub
      ((jet_line A.val dA.val).scale (chosen.H s t))
  have j := congrArg Six.val h.dBlue
  simp only [markedW,Six.withStart,Six.plus,Six.cat] at j
  have e := k.slope
  rw [← j, h.dRed.tree, h.dRed.two, add_sub_cancel_right,
    add_sub_cancel_right, h.dRed.last, add_sub_cancel_right] at e
  exact e

def emptyShift (t e : ℝ) (Z C B : Six) :=
  t*e*(t*B.empty) / coupledDen t e (q0 t e Z C) Z.empty

theorem Variation.empty_shift :
    dA.empty = emptyShift t A.empty Z C B := by
  have e := h.empty.value
  simp only [offset,Six.plus,Six.scale,zero_mul,add_zero] at e
  have w := congrArg Six.empty h.dBlue
  have q := congrArg Six.empty h.dChild
  simp only [markedW,markedQ,Six.withStart,Six.plus,Six.cat,Six.scale] at w q
  rw [← h.dRed.empty] at w
  rw [emptyShift, q0,e,eq_div_iff h.denoms.1,coupledDen,simpleDen]
  linear_combination (1-t*A.empty*chosen.x)*w + t*A.empty*q

end
end Domino.Motif.Eight
