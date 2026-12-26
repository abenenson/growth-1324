module

public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.SimpleZero

/-! # The promoted block of the packed evaluator

After elimination a promoted parent is a linear form of its source and value plus `τ` times its known vector.
`BlkRel` lists what the stored coefficients of that form must enclose, at a zero of the undepthed divisor. The value
is a quotient of the form zero by zero there, so one order is lost. The anchor is read before that division. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. The exact linear forms -/

/-- The six unit vectors, in the order of the coordinates. -/
def unitS : ℕ → Six
  | 0 => ⟨1,0,0,0,0,0⟩
  | 1 => ⟨0,1,0,0,0,0⟩
  | 2 => ⟨0,0,1,0,0,0⟩
  | 3 => ⟨0,0,0,1,0,0⟩
  | 4 => ⟨0,0,0,0,1,0⟩
  | _ => ⟨0,0,0,0,0,1⟩

/-- The parent without its known vector, from a source `B` and a value `x`, for any block. -/
def upB (m : Eight.Block) (t : ℝ) (Z B : Six) (x : ℝ) : Six :=
  ((m.solve B x).scale chosen.x).plus (((Eight.restore t x (m.solve B x)).cat Z).scale t)

/-- It is linear in the pair, and only the displayed entries can be nonzero. -/
theorem upB_eq (m : Eight.Block) (t : ℝ) (Z B : Six) (x : ℝ) : upB m t Z B x =
    ⟨(upB m t Z (unitS 0) 0).empty*B.empty,
      (upB m t Z (unitS 0) 0).single*B.empty+(upB m t Z (unitS 1) 0).single*B.single,
      (upB m t Z (unitS 2) 0).val*B.val+(upB m t Z zeroSix 1).val*x,
      ((upB m t Z (unitS 0) 0).l*B.empty+(upB m t Z (unitS 3) 0).l*B.l)+(upB m t Z zeroSix 1).l*x,
      (((upB m t Z (unitS 0) 0).tree*B.empty+(upB m t Z (unitS 3) 0).tree*B.l)+
        (upB m t Z (unitS 4) 0).tree*B.tree)+(upB m t Z zeroSix 1).tree*x,
      ((((upB m t Z (unitS 0) 0).ll*B.empty+(upB m t Z (unitS 1) 0).ll*B.single)+
        (upB m t Z (unitS 3) 0).ll*B.l)+(upB m t Z (unitS 5) 0).ll*B.ll)+(upB m t Z zeroSix 1).ll*x⟩ := by
  apply six_ext <;>
    simp only [upB,unitS,zeroSix,Eight.Block.solve,Eight.Block.empty,Eight.Block.ke,Eight.Block.single,
      Eight.Block.kj,Eight.Block.valPart,Eight.Block.lastPart,Eight.Block.treePart,Eight.Block.twoPart,
      Eight.restore,Six.scale,Six.plus,Six.cat] <;> ring

/-- `J` of the solution with value zero is linear in the source. -/
theorem top_eq (m : Eight.Block) (s t : ℝ) (B : Six) : chosen.J s t (m.solve B 0) =
    ((((chosen.J s t (m.solve (unitS 0) 0)*B.empty+chosen.J s t (m.solve (unitS 1) 0)*B.single)+
      chosen.J s t (m.solve (unitS 2) 0)*B.val)+(chosen.J s t (m.solve (unitS 3) 0)*B.l+
        chosen.J s t (m.solve (unitS 4) 0)*B.tree))+chosen.J s t (m.solve (unitS 5) 0)*B.ll) := by
  simp only [unitS,Weights.J,Eight.Block.solve,Eight.Block.empty,Eight.Block.ke,Eight.Block.single,
    Eight.Block.kj,Eight.Block.valPart,Eight.Block.lastPart,Eight.Block.treePart,Eight.Block.twoPart]
  ring

/-- The parent without its known vector at the marker `y`. -/
def upAt (B : Six) (x y : ℝ) : Six := upB (siteBlock none τ y) τ (lastSix y τ) B x

/-- `cs * anchor` at a zero of the divisor, as a linear form of the source. -/
def topAt (B : Six) (y : ℝ) : ℝ := chosen.J y τ ((siteBlock none τ y).solve B 0)

/-- The promoted parent is that linear form of its source and its value, plus `t * known`. -/
theorem parent_split {y : ℝ} (hy : y ∈ Ioo 0 actual.marker) (a c : Forest) : stateK none true (.node c a) y τ =
    (upAt (sourceVector none a c y τ) (stateA none true (.node c a) y τ).val y).plus
      ((knownVector none a c y τ).scale τ) := by
  have t := actual.cert.turn
  have o := actual.cert.off
  have r := t.end_red o hy none true (.node c a)
  have w : stateW none true (.node c a) y τ =
      (siteBlock none τ y).solve (sourceVector none a c y τ) (stateA none true (.node c a) y τ).val :=
    (siteBlock none τ y).recover (pivots_below hy none) r (t.end_transfer o hy none a c)
  have e : stateA none true (.node c a) y τ = Eight.restore τ (stateA none true (.node c a) y τ).val
      ((siteBlock none τ y).solve (sourceVector none a c y τ) (stateA none true (.node c a) y τ).val) := by
    rw [← w]
    exact r.restore_eq
  have p : stateK none true (.node c a) y τ = ((stateW none true (.node c a) y τ).scale chosen.x).plus
      ((((stateA none true (.node c a) y τ).cat (lastSix y τ)).plus (knownVector none a c y τ)).scale τ) :=
    t.end_promoted_parent o hy none a c
  have q {A B : Six} (hA : A = Eight.restore τ (stateA none true (.node c a) y τ).val B) :
      ((B.scale chosen.x).plus (((A.cat (lastSix y τ)).plus (knownVector none a c y τ)).scale τ)) =
        ((B.scale chosen.x).plus (((Eight.restore τ (stateA none true (.node c a) y τ).val B).cat
          (lastSix y τ)).scale τ)).plus ((knownVector none a c y τ).scale τ) := by
    rw [hA]
    apply six_ext <;> simp only [Six.plus,Six.scale] <;> ring
  rw [p,w]
  exact q e

/-! ## 2. The constants of the block -/

/-- What the constants of `Kit.none` must enclose at a zero `s` of the undepthed divisor. -/
structure BlkRel (n : ℕ) (s : ℝ) (k : Blk) : Prop where
  top : VecRel (Rel n n s) k.top ⟨fun y ↦ topAt (unitS 0) y,fun y ↦ topAt (unitS 1) y,fun y ↦ topAt (unitS 2) y,
    fun y ↦ topAt (unitS 3) y,fun y ↦ topAt (unitS 4) y,fun y ↦ topAt (unitS 5) y⟩
  a00 : Rel n n s k.a00 fun y ↦ (upAt (unitS 0) 0 y).empty
  a10 : Rel n n s k.a10 fun y ↦ (upAt (unitS 0) 0 y).single
  a11 : Rel n n s k.a11 fun y ↦ (upAt (unitS 1) 0 y).single
  a22 : Rel n n s k.a22 fun y ↦ (upAt (unitS 2) 0 y).val
  a30 : Rel n n s k.a30 fun y ↦ (upAt (unitS 0) 0 y).l
  a33 : Rel n n s k.a33 fun y ↦ (upAt (unitS 3) 0 y).l
  a40 : Rel n n s k.a40 fun y ↦ (upAt (unitS 0) 0 y).tree
  a43 : Rel n n s k.a43 fun y ↦ (upAt (unitS 3) 0 y).tree
  a44 : Rel n n s k.a44 fun y ↦ (upAt (unitS 4) 0 y).tree
  a50 : Rel n n s k.a50 fun y ↦ (upAt (unitS 0) 0 y).ll
  a51 : Rel n n s k.a51 fun y ↦ (upAt (unitS 1) 0 y).ll
  a53 : Rel n n s k.a53 fun y ↦ (upAt (unitS 3) 0 y).ll
  a55 : Rel n n s k.a55 fun y ↦ (upAt (unitS 5) 0 y).ll
  v2 : Rel n n s k.v2 fun y ↦ (upAt zeroSix 1 y).val
  v3 : Rel n n s k.v3 fun y ↦ (upAt zeroSix 1 y).l
  v4 : Rel n n s k.v4 fun y ↦ (upAt zeroSix 1 y).tree
  v5 : Rel n n s k.v5 fun y ↦ (upAt zeroSix 1 y).ll
  /-- The inverse of the divisor without its simple zero, at one order less. -/
  inv : ∃ q : ℝ → ℝ, AnalyticAt ℝ q s ∧ q s ≠ 0 ∧
    (∀ᶠ y in 𝓝 s, siteDiv none τ y = (y-s)*q y) ∧ Rel n (n-1) s k.inv fun y ↦ (q y)⁻¹

/-- A constant of length one does not see the site. -/
theorem const_site {u s v : ℝ} {a : Pk} (h : Rel 1 1 u a fun _ ↦ v) : Rel 1 1 s a fun _ ↦ v := by
  refine ⟨analyticAt_const,fun z ↦ ?_⟩
  obtain ⟨c,ρ,γ,r,e⟩ := h.2 z
  refine ⟨c,ρ,γ,r,fun k hk ↦ ?_⟩
  have g := e k hk
  obtain rfl : k = 0 := by omega
  rw [tay_zero] at g ⊢
  exact g

section Block
variable (P : PackLaws) {n m : ℕ} {s : ℝ} {z : Kit} {k : Blk} (Z : KitRel n s z) (B : BlkRel n s k)
include P Z B

theorem dot_rel (hm : m ≤ n) {V : V6} {A : ℝ → Six} (h : VecRel (Rel n m s) V (lift A)) :
    Rel n m s (z.dot k.top V) fun y ↦ topAt (A y) y := by
  have T := vec_weaken P B.top hm
  have r := P.add hm (P.add hm (P.add hm (P.add hm (P.mul Z.small hm T.empty h.empty)
    (P.mul Z.small hm T.single h.single)) (P.mul Z.small hm T.val h.val))
      (P.add hm (P.mul Z.small hm T.l h.l) (P.mul Z.small hm T.tree h.tree))) (P.mul Z.small hm T.ll h.ll)
  unfold Kit.dot
  rw [Z.p]
  exact P.congr r (.of_eq (funext fun y ↦ (top_eq (siteBlock none τ y) y τ (A y)).symm))

theorem up_rel (hm : m ≤ n) {V : V6} {A : ℝ → Six} (h : VecRel (Rel n m s) V (lift A)) {x : Pk} {X : ℝ → ℝ}
    (hx : Rel n m s x X) : VecRel (Rel n m s) (z.parent k V x) (lift fun y ↦ upAt (A y) (X y) y) := by
  have M {a b : Pk} {f g : ℝ → ℝ} (ha : Rel n n s a f) (hb : Rel n m s b g) :
      Rel n m s (a.mul (par n) b) (f*g) := P.mul Z.small hm (P.weaken ha hm) hb
  have r : VecRel (Rel n m s) (z.parent k V x) (lift fun y ↦
      (⟨(upAt (unitS 0) 0 y).empty*(A y).empty,
        (upAt (unitS 0) 0 y).single*(A y).empty+(upAt (unitS 1) 0 y).single*(A y).single,
        (upAt (unitS 2) 0 y).val*(A y).val+(upAt zeroSix 1 y).val*X y,
        ((upAt (unitS 0) 0 y).l*(A y).empty+(upAt (unitS 3) 0 y).l*(A y).l)+(upAt zeroSix 1 y).l*X y,
        (((upAt (unitS 0) 0 y).tree*(A y).empty+(upAt (unitS 3) 0 y).tree*(A y).l)+
          (upAt (unitS 4) 0 y).tree*(A y).tree)+(upAt zeroSix 1 y).tree*X y,
        ((((upAt (unitS 0) 0 y).ll*(A y).empty+(upAt (unitS 1) 0 y).ll*(A y).single)+
          (upAt (unitS 3) 0 y).ll*(A y).l)+(upAt (unitS 5) 0 y).ll*(A y).ll)+(upAt zeroSix 1 y).ll*X y⟩ :
            Six)) := by
    unfold Kit.parent
    rw [Z.p]
    exact ⟨M B.a00 h.empty,P.add hm (M B.a10 h.empty) (M B.a11 h.single),
      P.add hm (M B.a22 h.val) (M B.v2 hx),P.add hm (P.add hm (M B.a30 h.empty) (M B.a33 h.l)) (M B.v3 hx),
      P.add hm (P.add hm (P.add hm (M B.a40 h.empty) (M B.a43 h.l)) (M B.a44 h.tree)) (M B.v4 hx),
      P.add hm (P.add hm (P.add hm (P.add hm (M B.a50 h.empty) (M B.a51 h.single)) (M B.a53 h.l))
        (M B.a55 h.ll)) (M B.v5 hx)⟩
  exact vec_near P r (.of_eq (funext fun y ↦ (upB_eq (siteBlock none τ y) τ (lastSix y τ) (A y) (X y)).symm))

variable (hs : s ∈ Ioo 0 actual.marker) (zero : siteDiv none τ s = 0)

include hs zero in
/-- THE ANCHOR of a promoted label at a zero of its divisor, from any order that is still valid. -/
theorem promoted_mark (pos : 0 < m) (hm : m ≤ n) {a c : Forest} {V : V6} {r : ℝ}
    (h : VecRel (Rel n m s) V (lift fun y ↦ sourceVector none a c y τ)) :
    Rel 1 1 r (markOf (par 1) z (z.dot k.top V)) fun _ ↦ anchored none true (.node c a) τ := by
  have q := P.mul (n := 1) (by norm_num) le_rfl (P.head pos hm (dot_rel P Z B hm h) s) Z.ics
  unfold markOf
  rw [Pk.strict_eq]
  refine const_site (P.congr q (.of_eq (funext fun _ ↦ ?_)))
  rw [show anchored none true (.node c a) τ = _ from
    actual.cert.turn.end_cancel actual.cert.off hs none a c (pivots_below hs none) zero]
  exact mul_one_div _ _

include hs in
/-- THE VALUE of a promoted label, cancelling the divisor's simple zero from the numerator. One order is lost. -/
theorem promoted_value (le : m+1 ≤ n) {a c : Forest} {V : V6} {b : Pk} {r : ℝ}
    (h : VecRel (Rel n (m+1) s) V (lift fun y ↦ sourceVector none a c y τ))
    (hb : Rel 1 1 r b fun _ ↦ anchored none true (.node c a) τ) :
    Rel n m s (valueAtZero z k.inv (z.dot k.top V) b) fun y ↦ (stateA none true (.node c a) y τ).val := by
  obtain ⟨q,an,nz,e,hi⟩ := B.inv
  have v : AnalyticAt ℝ (fun y ↦ (stateA none true (.node c a) y τ).val) s :=
    (actual.cert.turn.end_six actual.cert.off hs le_rfl (label_bound none true (.node c a))).val
  have f : AnalyticAt ℝ (fun y ↦ q y*(stateA none true (.node c a) y τ).val) s := an.mul v
  have p : Rel n (m+1) s (z.rest (z.dot k.top V) b)
      fun y ↦ (y-s)*(q y*(stateA none true (.node c a) y τ).val) := by
    refine P.congr (rest_rel P Z le (dot_rel P Z B le h) hb) ?_
    filter_upwards [e,Ioo_mem_nhds hs.1 hs.2] with y hy hy'
    have w := (siteBlock none τ y).residual (pivots_below hy' none)
      (actual.cert.turn.end_red actual.cert.off hy' none true (.node c a))
      (actual.cert.turn.end_transfer actual.cert.off hy' none a c)
    rw [← mul_assoc,← hy]
    exact w
  have t := P.shift le p f fun j _ ↦ (tay_factor f j).symm
  have w := P.tight (P.mul Z.small (Nat.le_of_succ_le le) (P.tight t) (P.weaken hi (by omega)))
  unfold valueAtZero
  rw [Pk.strict_eq,Z.p]
  refine P.congr w ?_
  filter_upwards [an.continuousAt.eventually_ne nz] with y hy
  change q y*(stateA none true (.node c a) y τ).val*(q y)⁻¹ = _
  rw [mul_comm (q y)]
  exact mul_inv_cancel_right₀ hy _
end Block

end
end Domino.Motif.Eight.Arith.Pack
