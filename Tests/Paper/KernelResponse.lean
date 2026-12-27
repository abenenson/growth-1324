import Tests.Paper.ResponseEquation

/-! # Appendix D.3, 𝓛_y(P) as a derivative of 𝒦

Add qP to the right side of (52), (eq:child), and keep s = y, t = θ(y), a = Y(y), Z and C fixed. The
coordinate of A at 𝟏_{U=∅} is determined by A = W and no longer by symmetry. Then
𝗃_s(W_q) - 𝗁_s Y(y) has the derivative 𝓛_y(P) at q = 0. This belongs to (44), (eq:response). -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
open Domino.Motif.Eight (Six unitSix)
open Set Topology
noncomputable section

/-- The equations for 𝒦 with qP on the right side of (52), (eq:child), where Q stands for W^ϖ. The
equation `empty` takes the place of the known value A_∅(1) in `KernelSystem`. -/
structure PerturbedSystem (s t a : ℝ) (P : Six) (q : ℝ) (A W Q : Six) : Prop where
  empty : A.empty = W.empty
  value : A.val = a
  single : A.single = W.single + t * A.empty
  first : A.l = W.l + t * A.val
  second : A.tree = W.tree + 0.7651 * t * A.l
  third : A.ll = W.ll + t * A.l
  blue : W = unitSix.plus ((A.cat Q).scale t)
  child : Q = (unitSix.plus
    (((A.cat ((Q.scale priceX).plus (vecZ s t))).plus (vecC s t)).scale t)).plus (P.scale q)

/-- The six coordinates of the vector A_q have the derivatives δA at q = 0. -/
structure VectorDerivative (A : ℝ → Six) (δA : Six) : Prop where
  empty : HasDerivAt (fun q ↦ (A q).empty) δA.empty 0
  single : HasDerivAt (fun q ↦ (A q).single) δA.single 0
  val : HasDerivAt (fun q ↦ (A q).val) δA.val 0
  l : HasDerivAt (fun q ↦ (A q).l) δA.l 0
  tree : HasDerivAt (fun q ↦ (A q).tree) δA.tree 0
  ll : HasDerivAt (fun q ↦ (A q).ll) δA.ll 0

private theorem same_six {A B : Six} (a : A.empty = B.empty) (b : A.single = B.single)
    (c : A.val = B.val) (d : A.l = B.l) (e : A.tree = B.tree) (f : A.ll = B.ll) : A = B := by
  cases A
  cases B
  simp only [Six.mk.injEq]
  exact ⟨a,b,c,d,e,f⟩

namespace VectorDerivative
variable {A B : ℝ → Six} {δA δB : Six}

private theorem unique (h : VectorDerivative A δA) (k : VectorDerivative A δB) : δA = δB :=
  same_six (h.empty.unique k.empty) (h.single.unique k.single) (h.val.unique k.val)
    (h.l.unique k.l) (h.tree.unique k.tree) (h.ll.unique k.ll)

private theorem congr (h : VectorDerivative A δA) (e : ∀ᶠ q in 𝓝 0, B q = A q) :
    VectorDerivative B δA :=
  ⟨h.empty.congr_of_eventuallyEq (e.mono fun _ k ↦ congrArg Six.empty k),
    h.single.congr_of_eventuallyEq (e.mono fun _ k ↦ congrArg Six.single k),
    h.val.congr_of_eventuallyEq (e.mono fun _ k ↦ congrArg Six.val k),
    h.l.congr_of_eventuallyEq (e.mono fun _ k ↦ congrArg Six.l k),
    h.tree.congr_of_eventuallyEq (e.mono fun _ k ↦ congrArg Six.tree k),
    h.ll.congr_of_eventuallyEq (e.mono fun _ k ↦ congrArg Six.ll k)⟩

private theorem plus (h : VectorDerivative A δA) (k : VectorDerivative B δB) :
    VectorDerivative (fun q ↦ (A q).plus (B q)) (δA.plus δB) :=
  ⟨h.empty.fun_add k.empty,h.single.fun_add k.single,h.val.fun_add k.val,h.l.fun_add k.l,
    h.tree.fun_add k.tree,h.ll.fun_add k.ll⟩

private theorem const (U : Six) : VectorDerivative (fun _ ↦ U) ⟨0,0,0,0,0,0⟩ :=
  ⟨hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_const _ _,
    hasDerivAt_const _ _,hasDerivAt_const _ _⟩

private theorem scale (h : VectorDerivative A δA) (c : ℝ) :
    VectorDerivative (fun q ↦ (A q).scale c) (δA.scale c) :=
  ⟨h.empty.const_mul c,h.single.const_mul c,h.val.const_mul c,h.l.const_mul c,
    h.tree.const_mul c,h.ll.const_mul c⟩

private theorem line (P : Six) : VectorDerivative (fun q ↦ P.scale q) P := by
  have h (r : ℝ) : HasDerivAt (fun q : ℝ ↦ q * r) r 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul_const r).congr_deriv (one_mul r)
  exact ⟨h _,h _,h _,h _,h _,h _⟩

/-- The product ⊛ is differentiated by the product rule. -/
private theorem cat (h : VectorDerivative A δA) (k : VectorDerivative B δB) :
    VectorDerivative (fun q ↦ (A q).cat (B q)) ((δA.cat (B 0)).plus ((A 0).cat δB)) := by
  constructor
  · exact h.empty.fun_mul k.empty
  · refine ((h.empty.fun_mul k.single).fun_add (h.single.fun_mul k.empty)).congr_deriv ?_
    simp only [Six.plus,Six.cat]
    ring
  · exact h.val.fun_mul k.val
  · refine ((h.l.fun_mul k.empty).fun_add (h.val.fun_mul k.l)).congr_deriv ?_
    simp only [Six.plus,Six.cat]
    ring
  · refine ((h.tree.fun_mul k.empty).fun_add (h.val.fun_mul k.tree)).congr_deriv ?_
    simp only [Six.plus,Six.cat]
    ring
  · refine (((h.ll.fun_mul k.empty).fun_add (h.l.fun_mul k.single)).fun_add
      (h.val.fun_mul k.ll)).congr_deriv ?_
    simp only [Six.plus,Six.cat]
    ring

end VectorDerivative

/-- The derivatives of the equations at q = 0 are the linear equations for δA, δW and δW^ϖ. -/
private theorem differentiate {s t a : ℝ} {P : Six} {A W Q : ℝ → Six} {δA δW δQ : Six}
    (near : ∀ᶠ q in 𝓝 0, PerturbedSystem s t a P q (A q) (W q) (Q q))
    (dA : VectorDerivative A δA) (dW : VectorDerivative W δW) (dQ : VectorDerivative Q δQ) :
    ResponseSystem s t (A 0) (Q 0) P δA δW δQ := by
  constructor
  · exact dA.val.unique
      ((hasDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq (near.mono fun _ h ↦ h.value))
  · exact dA.empty.unique (dW.empty.congr_of_eventuallyEq (near.mono fun _ h ↦ h.empty))
  · exact dA.single.unique ((dW.single.fun_add (dA.empty.const_mul t)).congr_of_eventuallyEq
      (near.mono fun _ h ↦ h.single))
  · exact dA.l.unique ((dW.l.fun_add (dA.val.const_mul t)).congr_of_eventuallyEq
      (near.mono fun _ h ↦ h.first))
  · exact dA.tree.unique ((dW.tree.fun_add (dA.l.const_mul (0.7651 * t))).congr_of_eventuallyEq
      (near.mono fun _ h ↦ h.second))
  · exact dA.ll.unique ((dW.ll.fun_add (dA.l.const_mul t)).congr_of_eventuallyEq
      (near.mono fun _ h ↦ h.third))
  · refine (dW.unique (((VectorDerivative.const unitSix).plus ((dA.cat dQ).scale t)).congr
      (near.mono fun _ h ↦ h.blue))).trans ?_
    apply same_six <;> simp only [Six.plus,Six.scale,Six.cat] <;> ring
  · refine (dQ.unique ((((VectorDerivative.const unitSix).plus
      (((dA.cat ((dQ.scale priceX).plus (VectorDerivative.const (vecZ s t)))).plus
        (VectorDerivative.const (vecC s t))).scale t)).plus (VectorDerivative.line P)).congr
      (near.mono fun _ h ↦ h.child))).trans ?_
    apply same_six <;> simp only [Six.plus,Six.scale,Six.cat] <;> ring

/-- 𝓛_y(P) is the derivative of 𝒦 with respect to q at q = 0, Appendix D.3. Let A_q, W_q and Q_q
solve the equations with qP for all q near 0, with a = Y(y) fixed, let them be differentiable at
q = 0, and let A₀ and Q₀ be the vectors A and W^ϖ on the curve. Then their derivatives solve the
linear equations for δA, δW and δW^ϖ, the number 𝗃_s(W_q) - 𝗁_s Y(y) is 𝒦(y,θ(y),Y(y)) at q = 0, and
its derivative there is 𝓛_y(P). That such vectors A_q, W_q and Q_q exist is a premise here. -/
theorem response_derivative {y : ℝ} (hy : y ∈ Ioo 0 y₀) (P : Six) {A W Q : ℝ → Six}
    {δA δW δQ : Six} (hA : A 0 = vecA y (θ y) (fun _ ↦ 1)) (hQ : Q 0 = vecW y (θ y) ϖstar)
    (near : ∀ᶠ q in 𝓝 0, PerturbedSystem y (θ y) (Y y) P q (A q) (W q) (Q q))
    (dA : VectorDerivative A δA) (dW : VectorDerivative W δW) (dQ : VectorDerivative Q δQ) :
    ResponseSystem y (θ y) (vecA y (θ y) (fun _ ↦ 1)) (vecW y (θ y) ϖstar) P δA δW δQ ∧
    jₛ y (θ y) (W 0) - hₛ y (θ y) * Y y = 𝒦 y (θ y) (Y y) ∧
    HasDerivAt (fun q ↦ jₛ y (θ y) (W q) - hₛ y (θ y) * Y y) (𝓛 y P) 0 := by
  have r := differentiate near dA dW dQ
  rw [hA,hQ] at r
  refine ⟨r,?_,?_⟩
  · have point : Used y (θ y) ∨ AtEnd y (θ y) := .inl (.inr ⟨y,hy.2,hy.1,le_rfl,rfl⟩)
    have k := series_system point
    have e := kernel_system (divisors_ne point) k
    have value : 𝓕 y (θ y) = Y y := (lemma22_curve.series y (Ioo_subset_Ioc_self hy)).2
    have w : W 0 = vecW y (θ y) (fun _ ↦ 1) := by
      have b := near.self_of_nhds.blue
      rw [hA,hQ] at b
      exact b.trans k.blue.symm
    rw [value] at e
    rw [w]
    exact e.symm
  · have u := response_solution hy P
    have l : 𝓛 y P = jₛ y (θ y) u.exists.choose.2.1 := dite_eq_left u.exists
    have v : u.exists.choose = (δA,δW,δQ) := u.unique u.exists.choose_spec r
    rw [l,v]
    exact (((dW.val.fun_add (dW.l.const_mul _)).fun_add (dW.tree.const_mul _)).fun_add
      (dW.ll.const_mul _)).sub_const _

/-- info: 'PaperLower.response_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms response_derivative

end
end PaperLower
