module

public import Growth1324.Lower.Analytic.Labels.Slices.ReducedLabels
public import Growth1324.Lower.Analytic.Labels.Values.ConvexValue

/-! # The scalar elimination and the full blue vector, over any arithmetic

`Growth1324.Lower.Markers.Cells.StateFormulas` has generic formulas for the red functional, the
small shapes and the two-label block. It takes the full vector `Q` of a slice as an input. This file
adds the formulas that produce it from the size, the marker and one value coordinate: the pure and
cut values, the two-by-two elimination, the full vector, and the residual whose root is the value.
Each formula is written once. Each has one soundness lemma, and one identity with the real
definition. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Det
open Forest

/-! ## 1. Formulas -/

section Formula
variable {α : Type} [Ops α]

/-- `u`, `k` and their size derivatives at one size. -/
structure Reds (α : Type) where
  u : α
  k : α
  du : α
  dk : α

def gapOf (r : Reds α) (s : α) : α := 1-r.k*s
def pureOf (r : Reds α) (s : α) : α := r.u/gapOf r s
def cutOf (r : Reds α) (s t : α) : α :=
  pureOf r s+t*(r.du*(1/gapOf r s)+r.u*(r.dk*s*(1/gapOf r s)*(1/gapOf r s)))

variable (K : Coef α)

def simpleDenOf (t b : α) : α := 1-t*b*K.x
def simpleOf (t b z c : α) : α := (1+t*(b*z+c))/simpleDenOf K t b
def coupledOf (t b q z : α) : α := (1-t*q)*simpleDenOf K t b-t*b*t*(K.x*q+z)
def solveAOf (t b q z r w : α) : α := (simpleDenOf K t b*r+t*b*w)/coupledOf K t b q z
def solveQOf (t b q z r w : α) : α := ((1-t*q)*w+t*(K.x*q+z)*r)/coupledOf K t b q z

/-- Same order as `recovered`. -/
def recoveredOf (t e v : α) (Z C : Vec α) : Vec α :=
  let q := simpleOf K t e Z.empty C.empty
  let f := simpleOf K t v Z.val C.val
  let j := solveQOf K t e q Z.empty (t*e) (t*(e*Z.single+C.single))
  let l := solveAOf K t v q Z.empty (t*v) (t*(v*Z.l+C.l))
  let w := solveAOf K t v q Z.empty (t*K.y*l) (t*(v*Z.tree+C.tree))
  let d := solveAOf K t v q Z.empty (t*l*j+t*l) (t*(l*(K.x*j+Z.single)+v*Z.ll+C.ll))
  ⟨0,0,1+t*(v*f),l-t*v,w-t*K.y*l,d-t*l⟩

def completeOf (t e v : α) (Z C : Vec α) : Vec α :=
  let j := solveAOf K t e (simpleOf K t e Z.empty C.empty) Z.empty (t*e)
    (t*(e*Z.single+C.single))
  let k := recoveredOf K t e v Z C
  ⟨e,j-t*e,k.val,k.l,k.tree,k.ll⟩

def startOf (c t : α) (A : Vec α) : Vec α :=
  ⟨c+t*A.empty,t*A.single,c+t*A.val,t*A.l,t*A.tree,t*A.ll⟩

/-- Same order as `fullQ`. -/
def fullOf (t e v : α) (Z C : Vec α) : Vec α :=
  let W := completeOf K t e v Z C
  (W.scale K.x).plus (startOf (1-K.x) t (((W.restore K.y t v).cat Z).plus C))

/-- The residual of the value equation, collected in `H - cs` and `cs`. `a` is the anchor. -/
def residualOf (k : Red α) (t e v : α) (Z C : Vec α) (a : α) : α :=
  k.J (recoveredOf K t e v Z C)-k.div*v-k.cs*a

/-- Solve the residual equation formally for the anchor by dividing by `k.cs`. -/
def baseOf (k : Red α) (t e v : α) (Z C : Vec α) : α :=
  (k.J (recoveredOf K t e v Z C)-k.div*v)/k.cs

/-- The undepthed block. `P` is the pure vector, before multiplication by the size. -/
def undepthedOf (t : α) (Q P Z : Vec α) : Block α := ⟨t,Q.scale t,P.scale t,Z.scale t⟩

/-- Four denominator guards. The simple denominators use `K.x` and `t` with `e` and `v`, respectively. -/
structure SolveSafe (safe : α → Prop) (t e v : α) (Z C : Vec α) : Prop where
  simpleE : safe (simpleDenOf K t e)
  simpleV : safe (simpleDenOf K t v)
  coupledE : safe (coupledOf K t e (simpleOf K t e Z.empty C.empty) Z.empty)
  coupledV : safe (coupledOf K t v (simpleOf K t e Z.empty C.empty) Z.empty)

end Formula

/-! ## 2. Soundness -/

section Proofs
variable {α ρ : Type} [Ops α] [Ops ρ] {rel : α → ρ → Prop} {safe : α → Prop}

structure RedsRel (rel : α → ρ → Prop) (r : Reds α) (R : Reds ρ) : Prop where
  u : rel r.u R.u
  k : rel r.k R.k
  du : rel r.du R.du
  dk : rel r.dk R.dk

variable (H : Sound rel safe)
include H

section Pure
variable {r : Reds α} {R : Reds ρ} (h : RedsRel rel r R) {s t : α} {S T : ρ}
include h

theorem gapRel (hs : rel s S) : rel (gapOf r s) (gapOf R S) := H.sub H.one (H.mul h.k hs)

theorem pureRel (hs : rel s S) (g : safe (gapOf r s)) : rel (pureOf r s) (pureOf R S) :=
  H.div g h.u (gapRel H h hs)

theorem cutRel (hs : rel s S) (ht : rel t T) (g : safe (gapOf r s)) :
    rel (cutOf r s t) (cutOf R S T) := by
  have i : rel (1/gapOf r s) (1/gapOf R S) := H.div g H.one (gapRel H h hs)
  exact H.add (pureRel H h hs g) (H.mul ht (H.add (H.mul h.du i)
    (H.mul h.u (H.mul (H.mul (H.mul h.dk hs) i) i))))
end Pure

variable {q : Coef α} {Q : Coef ρ} (hK : CoefRel (rel := rel) q Q) {t : α} {T : ρ} (ht : rel t T)
include hK ht

section Scalar
variable {b z c p r w : α} {B Z C P R W : ρ}

theorem simpleDenRel (hb : rel b B) : rel (simpleDenOf q t b) (simpleDenOf Q T B) :=
  H.sub H.one (H.mul (H.mul ht hb) hK.x)

theorem simpleRel (hb : rel b B) (hz : rel z Z) (hc : rel c C) (g : safe (simpleDenOf q t b)) :
    rel (simpleOf q t b z c) (simpleOf Q T B Z C) :=
  H.div g (H.add H.one (H.mul ht (H.add (H.mul hb hz) hc))) (simpleDenRel H hK ht hb)

theorem coupledRel (hb : rel b B) (hp : rel p P) (hz : rel z Z) :
    rel (coupledOf q t b p z) (coupledOf Q T B P Z) :=
  H.sub (H.mul (H.sub H.one (H.mul ht hp)) (simpleDenRel H hK ht hb))
    (H.mul (H.mul (H.mul ht hb) ht) (H.add (H.mul hK.x hp) hz))

theorem solveARel (hb : rel b B) (hp : rel p P) (hz : rel z Z) (hr : rel r R) (hw : rel w W)
    (g : safe (coupledOf q t b p z)) :
    rel (solveAOf q t b p z r w) (solveAOf Q T B P Z R W) :=
  H.div g (H.add (H.mul (simpleDenRel H hK ht hb) hr) (H.mul (H.mul ht hb) hw))
    (coupledRel H hK ht hb hp hz)

theorem solveQRel (hb : rel b B) (hp : rel p P) (hz : rel z Z) (hr : rel r R) (hw : rel w W)
    (g : safe (coupledOf q t b p z)) :
    rel (solveQOf q t b p z r w) (solveQOf Q T B P Z R W) :=
  H.div g (H.add (H.mul (H.sub H.one (H.mul ht hp)) hw)
    (H.mul (H.mul ht (H.add (H.mul hK.x hp) hz)) hr)) (coupledRel H hK ht hb hp hz)
end Scalar

section Vector
variable {e v : α} {E V : ρ} (he : rel e E) (hv : rel v V) {z c : Vec α} {Z C : Vec ρ}
  (hz : VecRel rel z Z) (hc : VecRel rel c C) (g : SolveSafe q safe t e v z c)
include he hv hz hc g

theorem recoveredRel : VecRel rel (recoveredOf q t e v z c) (recoveredOf Q T E V Z C) := by
  have p := simpleRel H hK ht he hz.empty hc.empty g.simpleE
  have f := simpleRel H hK ht hv hz.val hc.val g.simpleV
  have j := solveQRel H hK ht he p hz.empty (H.mul ht he)
    (H.mul ht (H.add (H.mul he hz.single) hc.single)) g.coupledE
  have l := solveARel H hK ht hv p hz.empty (H.mul ht hv)
    (H.mul ht (H.add (H.mul hv hz.l) hc.l)) g.coupledV
  have w := solveARel H hK ht hv p hz.empty (H.mul (H.mul ht hK.y) l)
    (H.mul ht (H.add (H.mul hv hz.tree) hc.tree)) g.coupledV
  have d := solveARel H hK ht hv p hz.empty (H.add (H.mul (H.mul ht l) j) (H.mul ht l))
    (H.mul ht (H.add (H.add (H.mul l (H.add (H.mul hK.x j) hz.single)) (H.mul hv hz.ll)) hc.ll))
    g.coupledV
  exact ⟨H.zero,H.zero,H.add H.one (H.mul ht (H.mul hv f)),H.sub l (H.mul ht hv),
    H.sub w (H.mul (H.mul ht hK.y) l),H.sub d (H.mul ht l)⟩

theorem completeRel : VecRel rel (completeOf q t e v z c) (completeOf Q T E V Z C) := by
  have p := simpleRel H hK ht he hz.empty hc.empty g.simpleE
  have j := solveARel H hK ht he p hz.empty (H.mul ht he)
    (H.mul ht (H.add (H.mul he hz.single) hc.single)) g.coupledE
  have k := recoveredRel H hK ht he hv hz hc g
  exact ⟨he,H.sub j (H.mul ht he),k.val,k.l,k.tree,k.ll⟩

theorem fullRel : VecRel rel (fullOf q t e v z c) (fullOf Q T E V Z C) := by
  have W := completeRel H hK ht he hv hz hc g
  have A := H.vplus (H.vcat (H.vrestore hK.y ht hv W) hz) hc
  have o := H.sub H.one hK.x
  have S : VecRel rel
      (startOf (1-q.x) t ((((completeOf q t e v z c).restore q.y t v).cat z).plus c))
      (startOf (1-Q.x) T ((((completeOf Q T E V Z C).restore Q.y T V).cat Z).plus C)) :=
    ⟨H.add o (H.mul ht A.empty),H.mul ht A.single,H.add o (H.mul ht A.val),H.mul ht A.l,
      H.mul ht A.tree,H.mul ht A.ll⟩
  exact H.vplus (H.vscale hK.x W) S

variable {k : Red α} {L : Red ρ} (hk : RedRel (rel := rel) k L)
include hk

theorem residualRel {a : α} {A : ρ} (ha : rel a A) :
    rel (residualOf q k t e v z c a) (residualOf Q L T E V Z C A) :=
  H.sub (H.sub (H.jRel hk (recoveredRel H hK ht he hv hz hc g)) (H.mul hk.div hv))
    (H.mul hk.cs ha)

theorem baseRel (gc : safe k.cs) :
    rel (baseOf q k t e v z c) (baseOf Q L T E V Z C) :=
  H.div gc (H.sub (H.jRel hk (recoveredRel H hK ht he hv hz hc g)) (H.mul hk.div hv)) hk.cs
end Vector

omit hK in
theorem undepthedRel {a p z : Vec α} {A P Z : Vec ρ} (ha : VecRel rel a A)
    (hp : VecRel rel p P) (hz : VecRel rel z Z) :
    BlockRel (rel := rel) (undepthedOf t a p z) (undepthedOf T A P Z) :=
  ⟨ht,H.vscale ht ha,H.vscale ht hp,H.vscale ht hz⟩

end Proofs

/-! ## 3. The same formulas at real numbers are the given definitions -/

noncomputable section
open Weights Set Filter Topology

def realReds (t : ℝ) : Reds ℝ := ⟨Eight.u t,Eight.k t,deriv Eight.u t,deriv Eight.k t⟩

theorem pure_real (s t : ℝ) : pureOf (realReds t) s = pureValue s t := rfl

theorem cut_real {s t : ℝ} (ht : t ∈ Icc (0:ℝ) (9/50)) (hs : s ≤ 1) :
    cutOf (realReds t) s t = cutValue s t := by
  have p : 1-Eight.k t*s ≠ 0 := (k_bound ht.1 (Station.time_hi ht) hs).ne'
  rw [Station.cut_formula (Station.red_u.an _ ht).differentiableAt
    (Station.red_k.an _ ht).differentiableAt p,← one_div]
  rfl

theorem recovered_real (t e v : ℝ) (Z C : Six) :
    recoveredOf coefR t e v (vec Z) (vec C) = vec (recovered t e v Z C) := rfl

theorem complete_real (t e v : ℝ) (Z C : Six) :
    completeOf coefR t e v (vec Z) (vec C) = vec (completeW t e v Z C) := rfl

theorem full_real (s t y : ℝ) :
    fullOf coefR t (Eight.u t) y (vec (lastSix s t)) (vec (wholeSix s t)) =
      vec (fullQ (s,t,y)) := rfl

/-- The generic residual is the vertical residual. The two orders of the terms differ. -/
theorem residual_real (s t y a : ℝ) :
    residualOf coefR (redR s t) t (Eight.u t) y (vec (lastSix s t)) (vec (wholeSix s t)) a =
      vertical s t a y := by
  have e : residualOf coefR (redR s t) t (Eight.u t) y (vec (lastSix s t))
      (vec (wholeSix s t)) a =
      chosen.J s t (recovered t (Eight.u t) y (lastSix s t) (wholeSix s t))-
        redDiv t s*y-chosen.cs s t*a := rfl
  have k : kernel8 (s,t,y) =
      chosen.J s t (recovered t (Eight.u t) y (lastSix s t) (wholeSix s t))-
        chosen.H s t*y := rfl
  rw [e,vertical,k,redDiv]
  ring

theorem base_real (s t y : ℝ) (nz : chosen.cs s t ≠ 0) :
    baseOf coefR (redR s t) t (Eight.u t) y (vec (lastSix s t)) (vec (wholeSix s t)) =
      y+kernel8 (s,t,y)/chosen.cs s t := by
  have e : baseOf coefR (redR s t) t (Eight.u t) y (vec (lastSix s t)) (vec (wholeSix s t)) =
      (chosen.J s t (recovered t (Eight.u t) y (lastSix s t) (wholeSix s t))-
        redDiv t s*y)/chosen.cs s t := rfl
  have k : kernel8 (s,t,y) =
      chosen.J s t (recovered t (Eight.u t) y (lastSix s t) (wholeSix s t))-
        chosen.H s t*y := rfl
  rw [e,k,redDiv,div_eq_iff nz,add_mul,div_mul_cancel₀ _ nz]
  ring

/-- The frozen block without depth. -/
theorem undepthed_real (s t y : ℝ) :
    undepthedOf t (vec (fullQ (s,t,y))) (vec (pureSix s t)) (vec (lastSix s t)) =
      Promoted.blockVec (frozenBlock none (s,t,y)) := rfl

/-- The divisor of the undepthed block, with `none` passed to `frozenBlock` on the right. -/
theorem divisor_real (s t y : ℝ) :
    (undepthedOf t (vec (fullQ (s,t,y))) (vec (pureSix s t)) (vec (lastSix s t))).divisor
      coefR (redR s t) = (frozenBlock none (s,t,y)).divisor s := rfl

theorem pure_vec (s t : ℝ) :
    Vec.unit.restore coefR.y t (pureValue s t) = vec (pureSix s t) := rfl

end
end Domino.Motif.Eight.Arith.Det
