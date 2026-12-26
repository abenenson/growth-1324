module

public import Growth1324.Lower.Analytic.Labels.Values.ZeroSeries

/-! # Taylor cells of the actual value coordinate at a marker

`markerValue τ` is the root of the residual `vertical` at every marker below the turn. A bracket gives its
value at one marker. This file computes the higher Taylor coefficients, one order at a time.

If all coefficients below order `j+1` are known and the coefficient of order `j+1` is an unknown number `h`,
then every formula of the residual has a top coefficient `p+q*h`. The residual vanishes near the marker, so
`h = -p/q` when `nextTest` certifies `q ≠ 0`. `TopRel` tracks the affine form, and the generic lemmas of the state and
value formulas do the rest. No derivative of the residual is written down, and no number is supplied here. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Det
open Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Taylor coefficients of sums, constants and products -/

theorem tay_const (x s : ℝ) (i : ℕ) : tay (fun _ ↦ x) s (i+1) = 0 := by
  simp [tay,iteratedDeriv_const]

theorem tay_add {f g : ℝ → ℝ} {s : ℝ} (hf : AnalyticAt ℝ f s) (hg : AnalyticAt ℝ g s) (i : ℕ) :
    tay (f+g) s i = tay f s i+tay g s i := by
  rw [tay,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,add_div]
  rfl

theorem tay_sub {f g : ℝ → ℝ} {s : ℝ} (hf : AnalyticAt ℝ f s) (hg : AnalyticAt ℝ g s) (i : ℕ) :
    tay (f-g) s i = tay f s i-tay g s i := by
  rw [tay,iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,sub_div]
  rfl

section Split
variable {α : Type} [Ops α]

/-- The inner terms of the coefficient `j+1` of a product. -/
def midOf (j : ℕ) (a b : ℕ → α) : α := upTo j fun i ↦ a (i+1)*b (j-i)
end Split

theorem upTo_split (j : ℕ) (F : ℕ → ℝ) :
    upTo (j+2) F = F 0+upTo j (fun i ↦ F (i+1))+F (j+1) := by
  rw [upTo_real,upTo_real,Finset.sum_range_succ,Finset.sum_range_succ']
  ring

theorem tay_mul_split {f g : ℝ → ℝ} {s : ℝ} (hf : AnalyticAt ℝ f s) (hg : AnalyticAt ℝ g s) (j : ℕ) :
    tay (f*g) s (j+1) = tay f s 0*tay g s (j+1)+midOf j (tay f s) (tay g s)+
      tay f s (j+1)*tay g s 0 := by
  rw [tay_mul hf hg,upTo_split]
  simp only [midOf,Nat.add_sub_add_right,Nat.sub_self,Nat.sub_zero]

/-! ## 2. The top coefficient is affine in the unknown -/

/-- A series known below order `j+1`, with its coefficient of order `j+1` in the form `p+q*h`. -/
structure Top (j : ℕ) (α : Type) where
  low : Ser (j+1) α
  p : α
  q : α

instance topOps {α : Type} [Ops α] (j : ℕ) : Ops (Top j α) where
  add a b := ⟨a.low+b.low,a.p+b.p,a.q+b.q⟩
  sub a b := ⟨a.low-b.low,a.p-b.p,a.q-b.q⟩
  mul a b := ⟨a.low*b.low,a.low.co 0*b.p+midOf j a.low.co b.low.co+a.p*b.low.co 0,
    a.low.co 0*b.q+a.q*b.low.co 0⟩
  div a b := ⟨a.low/b.low,
    (a.p-(a.low/b.low).co 0*b.p-midOf j (a.low/b.low).co b.low.co)/b.low.co 0,
    (a.q-(a.low/b.low).co 0*b.q)/b.low.co 0⟩
  zero := ⟨0,0,0⟩
  one := ⟨1,0,0⟩

structure TopRel (j : ℕ) (h s : ℝ) (a : Top j Num) (f : ℝ → ℝ) : Prop where
  low : Taylor (j+1) s a.low f
  top : ∃ p q : ℝ, Holds a.p p ∧ Holds a.q q ∧ tay f s (j+1) = p+q*h

theorem mid_rel {j : ℕ} {s : ℝ} {a b : Ser (j+1) Num} {f g : ℝ → ℝ} (ha : Taylor (j+1) s a f)
    (hb : Taylor (j+1) s b g) : Holds (midOf j a.co b.co) (midOf j (tay f s) (tay g s)) :=
  upTo_rel (cellSound 31) j fun i hi ↦
    (cellSound 31).mul (ha.2 (i+1) (by omega)) (hb.2 (j-i) (by omega))

theorem topSound (j : ℕ) (h s : ℝ) :
    Sound (TopRel j h s) (fun b ↦ (b.low.co 0).Safe) where
  zero := by
    refine ⟨(taylorSound le_rfl (Nat.succ_pos j) s).zero,0,0,(cellSound 31).zero,(cellSound 31).zero,?_⟩
    change tay (fun _ ↦ (0:ℝ)) s (j+1) = 0+0*h
    rw [tay_const,zero_mul,add_zero]
  one := by
    refine ⟨(taylorSound le_rfl (Nat.succ_pos j) s).one,0,0,(cellSound 31).zero,(cellSound 31).zero,?_⟩
    change tay (fun _ ↦ (1:ℝ)) s (j+1) = 0+0*h
    rw [tay_const,zero_mul,add_zero]
  add {a b f g} ha hb := by
    obtain ⟨p,q,hp,hq,e⟩ := ha.top
    obtain ⟨p',q',hp',hq',e'⟩ := hb.top
    refine ⟨(taylorSound le_rfl (Nat.succ_pos j) s).add ha.low hb.low,p+p',q+q',
      (cellSound 31).add hp hp',(cellSound 31).add hq hq',?_⟩
    refine (tay_add ha.low.1 hb.low.1 (j+1)).trans ?_
    rw [e,e']
    ring
  sub {a b f g} ha hb := by
    obtain ⟨p,q,hp,hq,e⟩ := ha.top
    obtain ⟨p',q',hp',hq',e'⟩ := hb.top
    refine ⟨(taylorSound le_rfl (Nat.succ_pos j) s).sub ha.low hb.low,p-p',q-q',
      (cellSound 31).sub hp hp',(cellSound 31).sub hq hq',?_⟩
    refine (tay_sub ha.low.1 hb.low.1 (j+1)).trans ?_
    rw [e,e']
    ring
  mul {a b f g} ha hb := by
    obtain ⟨p,q,hp,hq,e⟩ := ha.top
    obtain ⟨p',q',hp',hq',e'⟩ := hb.top
    have H := cellSound 31
    have x := ha.low.2 0 (Nat.succ_pos j)
    have y := hb.low.2 0 (Nat.succ_pos j)
    refine ⟨(taylorSound le_rfl (Nat.succ_pos j) s).mul ha.low hb.low,
      tay f s 0*p'+midOf j (tay f s) (tay g s)+p*tay g s 0,tay f s 0*q'+q*tay g s 0,
      H.add (H.add (H.mul x hp') (mid_rel ha.low hb.low)) (H.mul hp y),
      H.add (H.mul x hq') (H.mul hq y),?_⟩
    refine (tay_mul_split ha.low.1 hb.low.1 j).trans ?_
    rw [e,e']
    ring
  div {a b f g} safe ha hb := by
    obtain ⟨p,q,hp,hq,e⟩ := ha.top
    obtain ⟨p',q',hp',hq',e'⟩ := hb.top
    have H := cellSound 31
    have c := (taylorSound le_rfl (Nat.succ_pos j) s).div safe ha.low hb.low
    have x := c.2 0 (Nat.succ_pos j)
    have y := hb.low.2 0 (Nat.succ_pos j)
    have nz : tay g s 0 ≠ 0 := Promoted.guard_ne safe y
    have near : f =ᶠ[𝓝 s] (f/g)*g := by
      filter_upwards [hb.low.1.continuousAt.eventually_ne (tay_zero g s ▸ nz)] with z hz
      exact (div_mul_cancel₀ (f z) hz).symm
    have r := (tay_congr near (j+1)).trans (tay_mul_split c.1 hb.low.1 j)
    refine ⟨c,(p-tay (f/g) s 0*p'-midOf j (tay (f/g) s) (tay g s))/tay g s 0,
      (q-tay (f/g) s 0*q')/tay g s 0,
      H.div safe (H.sub (H.sub hp (H.mul x hp')) (mid_rel c hb.low)) y,
      H.div safe (H.sub hq (H.mul x hq')) y,?_⟩
    rw [e,e'] at r
    rw [div_mul_eq_mul_div,← add_div,eq_div_iff nz]
    linear_combination -r

/-! ## 3. One interface for both arithmetics -/

/-- What the formulas need from an arithmetic of germs at `s`: constants, the marker, change of the
representative, and a Boolean for its division guard. -/
structure Germ (s : ℝ) {β : Type} [Ops β] (con : Num → β) (var : β) (test : β → Bool)
    (rel : β → (ℝ → ℝ) → Prop) (safe : β → Prop) : Prop where
  sound : Sound rel safe
  con : ∀ {a x}, Holds a x → rel (con a) (fun _ ↦ x)
  var : rel var (fun y ↦ y)
  congr : ∀ {a f g}, rel a f → f =ᶠ[𝓝 s] g → rel a g
  test : ∀ {a}, test a = true → safe a

def serTest {n : ℕ} (a : Ser n Num) : Bool := safeB (a.co 0)
def topTest {j : ℕ} (a : Top j Num) : Bool := safeB (a.low.co 0)
def topCon {j : ℕ} (a : Num) : Top j Num := ⟨Det.con a,0,0⟩
def topVar {j : ℕ} (a : Num) : Top j Num := ⟨Det.var a,if j = 0 then 1 else 0,0⟩

theorem serGerm {n m : ℕ} (le : m ≤ n) (pos : 0 < m) {s : ℝ} {a : Num} (h : Holds a s) :
    Germ s (Det.con (n := n)) (Det.var a) serTest (Taylor (n := n) m s)
      (fun b ↦ (b.co 0).Safe) where
  sound := taylorSound le pos s
  con := con_sound
  var := var_sound h
  congr := Taylor.congr
  test := safeB_iff.mp

theorem topGerm (j : ℕ) (u : ℝ) {s : ℝ} {a : Num} (h : Holds a s) :
    Germ s (topCon (j := j)) (topVar a) topTest (TopRel j u s) (fun b ↦ (b.low.co 0).Safe) where
  sound := topSound j u s
  con {a x} h := by
    refine ⟨con_sound h,0,0,(cellSound 31).zero,(cellSound 31).zero,?_⟩
    rw [tay_const,zero_mul,add_zero]
  var := by
    refine ⟨var_sound h,if j = 0 then 1 else 0,0,?_,(cellSound 31).zero,?_⟩
    · by_cases e : j = 0
      · simp only [topVar,ite_eq_left e]
        exact (cellSound 31).one
      simp only [topVar,ite_eq_right e]
      exact (cellSound 31).zero
    rw [zero_mul,add_zero]
    have d : deriv (fun y : ℝ ↦ y) = fun _ ↦ 1 := deriv_id''
    by_cases e : j = 0
    · subst e
      simp [tay,iteratedDeriv_one]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e
    simp [tay,iteratedDeriv_succ',d,iteratedDeriv_const]
  congr {a f g} h e := ⟨h.low.congr e,by
    obtain ⟨p,q,hp,hq,t⟩ := h.top
    exact ⟨p,q,hp,hq,(tay_congr e (j+1)) ▸ t⟩⟩
  test := safeB_iff.mp

/-! ## 4. Red functional, shapes and local vectors over a germ arithmetic -/

section Frame
variable {β : Type} [Ops β] (con : Num → β) (var : β) (test : β → Bool)

def coefK : Coef β :=
  ⟨con coefC.x,con coefC.y,con coefC.c,con coefC.d,con coefC.a,con coefC.i,con coefC.o,
    con coefC.h,con coefC.b,con coefC.ell,con coefC.m⟩
def localK (w : Local Num) : Local β :=
  ⟨con w.j,con w.e,con w.h,con w.b,con w.a,con w.i,con w.o⟩
def redsK : Reds β := ⟨con redsC.u,con redsC.k,con redsC.du,con redsC.dk⟩

structure Frame (β : Type) where
  K : Coef β
  t : β
  u : β
  base : β
  red : Red β
  shapes : Shapes β
  put : Local Num → Local β

def frameOf : Frame β where
  K := coefK con
  t := con timeC
  u := con redsC.u
  base := con baseCell
  red := redOf (coefK con) var (con timeC)
  shapes := shapesOf (coefK con).y (con timeC) (pureOf (redsK con) var)
    (cutOf (redsK con) var (con timeC))
  put := localK con

def frameTest : Bool :=
  test (coefK con).x && (test var && test (gapOf (redsK con) var))

def Frame.last (F : Frame β) (w : Local Num) : Vec β := lastOf F.K (F.put w) F.shapes
def Frame.whole (F : Frame β) (w : Local Num) : Vec β := wholeOf F.K (F.put w) F.shapes

/-- The four pivots of the elimination at a value `v`. -/
def Frame.solves (F : Frame β) (v : β) : Bool :=
  test (simpleDenOf F.K F.t F.u) && (test (simpleDenOf F.K F.t v) &&
    (test (coupledOf F.K F.t F.u (simpleOf F.K F.t F.u (F.last plainC).empty (F.whole plainC).empty)
        (F.last plainC).empty) &&
      test (coupledOf F.K F.t v (simpleOf F.K F.t F.u (F.last plainC).empty (F.whole plainC).empty)
        (F.last plainC).empty)))

def Frame.res (F : Frame β) (v : β) : β :=
  residualOf F.K F.red F.t F.u v (F.last plainC) (F.whole plainC) F.base
def Frame.fullA (F : Frame β) (v : β) : Vec β :=
  (completeOf F.K F.t F.u v (F.last plainC) (F.whole plainC)).restore F.K.y F.t v
def Frame.fullQ (F : Frame β) (v : β) : Vec β :=
  fullOf F.K F.t F.u v (F.last plainC) (F.whole plainC)

structure FrameRel (rel : β → (ℝ → ℝ) → Prop) (F : Frame β) : Prop where
  K : CoefRel (rel := rel) F.K coefF
  t : rel F.t (fun _ ↦ τ)
  u : rel F.u (fun _ ↦ Eight.u τ)
  base : rel F.base (fun _ ↦ baseValue τ)
  red : RedRel (rel := rel) F.red redF
  shapes : ShapesRel (rel := rel) F.shapes shapesF
  put : ∀ {w W}, LocalRel (rel := Holds) w W → LocalRel (rel := rel) (F.put w) (localF W)
end Frame

/-! Three identities of the scalar formulas and of the slice tables, read as identities of curves. -/

section Curves
variable (v : ℝ → ℝ)

theorem lift_full : fullOf coefF (fun _ ↦ τ) (fun _ ↦ Eight.u τ) v (lift fun y ↦ lastLocal chosen y τ)
    (lift fun y ↦ wholeLocal chosen y τ) = lift fun y ↦ fullQ (y,τ,v y) := by
  have e (g : Vec ℝ → ℝ) : (fun y ↦ g (fullOf coefR τ (Eight.u τ) (v y) (vec (lastSix y τ))
      (vec (wholeSix y τ)))) = fun y ↦ g (vec (fullQ (y,τ,v y))) :=
    funext fun y ↦ congrArg g (full_real y τ (v y))
  exact Vec.ext (e Vec.empty) (e Vec.single) (e Vec.val) (e Vec.l) (e Vec.tree) (e Vec.ll)

theorem lift_complete : (completeOf coefF (fun _ ↦ τ) (fun _ ↦ Eight.u τ) v
    (lift fun y ↦ lastLocal chosen y τ) (lift fun y ↦ wholeLocal chosen y τ)).restore coefF.y
      (fun _ ↦ τ) v = lift fun y ↦ fullA (y,τ,v y) := by
  have e (g : Vec ℝ → ℝ) : (fun y ↦ g ((completeOf coefR τ (Eight.u τ) (v y) (vec (lastSix y τ))
      (vec (wholeSix y τ))).restore coefR.y τ (v y))) = fun y ↦ g (vec (fullA (y,τ,v y))) :=
    funext fun y ↦ congrArg g (fullA_real y τ (v y))
  exact Vec.ext (e Vec.empty) (e Vec.single) (e Vec.val) (e Vec.l) (e Vec.tree) (e Vec.ll)

theorem lift_res : residualOf coefF redF (fun _ ↦ τ) (fun _ ↦ Eight.u τ) v
    (lift fun y ↦ lastLocal chosen y τ) (lift fun y ↦ wholeLocal chosen y τ) (fun _ ↦ baseValue τ) =
      fun y ↦ vertical y τ (baseValue τ) (v y) :=
  funext fun y ↦ residual_real y τ (v y) (baseValue τ)
end Curves

theorem below_one {s : ℝ} (hs : s ∈ Ioo 0 actual.marker) : s < 1 :=
  (hs.2.trans marker_half).trans (by norm_num)

section FrameProofs
variable {β : Type} [Ops β] {con : Num → β} {var : β} {test : β → Bool}
  {rel : β → (ℝ → ℝ) → Prop} {safe : β → Prop} {s : ℝ}
  (G : Germ s con var test rel safe) (hs : s ∈ Ioo 0 actual.marker)
include G

include hs in
theorem frame_rel (g : frameTest con var test = true) : FrameRel rel (frameOf con var) := by
  simp only [frameTest,Bool.and_eq_true] at g
  obtain ⟨gx,gs,gg⟩ := g
  have H := G.sound
  have c := coef_sound
  have K : CoefRel (rel := rel) (coefK con) coefF :=
    ⟨G.con c.x,G.con c.y,G.con c.c,G.con c.d,G.con c.a,G.con c.i,G.con c.o,G.con c.h,G.con c.b,
      G.con c.ell,G.con c.m⟩
  have t : rel (con timeC) (fun _ ↦ τ) := G.con time_sound
  let R : Reds (ℝ → ℝ) := ⟨fun _ ↦ Eight.u τ,fun _ ↦ Eight.k τ,fun _ ↦ deriv Eight.u τ,
    fun _ ↦ deriv Eight.k τ⟩
  have r : RedsRel rel (redsK con) R :=
    ⟨G.con reds_sound.u,G.con reds_sound.k,G.con reds_sound.du,G.con reds_sound.dk⟩
  have pv : rel (pureOf (redsK con) var) (fun y ↦ pureValue y τ) := pureRel H r G.var (G.test gg)
  have cv : rel (cutOf (redsK con) var (con timeC)) (fun y ↦ cutValue y τ) := by
    refine G.congr (cutRel H r G.var t (G.test gg)) ?_
    filter_upwards [gt_mem_nhds (below_one hs)] with y hy
    exact cut_real time_domain hy.le
  exact {
    K := K
    t := t
    u := G.con reds_sound.u
    base := G.con base_value.1
    red := H.redRel K G.var t (G.test gx) (G.test gs)
    shapes := shapes_lift ▸ H.shapesRel K.y t pv cv
    put := fun h ↦ ⟨G.con h.j,G.con h.e,G.con h.h,G.con h.b,G.con h.a,G.con h.i,G.con h.o⟩ }

variable {F : Frame β} (f : FrameRel rel F)
include f

theorem last_rel {w : Local Num} {p : Weights} (h : LocalRel (rel := Holds) w (localR p)) :
    VecRel rel (F.last w) (lift fun y ↦ lastLocal p y τ) :=
  lift_last p ▸ G.sound.lastRel f.K (f.put h) f.shapes

theorem whole_rel {w : Local Num} {p : Weights} (h : LocalRel (rel := Holds) w (localR p)) :
    VecRel rel (F.whole w) (lift fun y ↦ wholeLocal p y τ) :=
  lift_whole p ▸ G.sound.wholeRel f.K (f.put h) f.shapes

omit f in
theorem solves_safe {v : β} (g : F.solves test v = true) :
    SolveSafe F.K safe F.t F.u v (F.last plainC) (F.whole plainC) := by
  simp only [Frame.solves,Bool.and_eq_true] at g
  obtain ⟨a,b,c,d⟩ := g
  exact ⟨G.test a,G.test b,G.test c,G.test d⟩

variable {v : β} (hv : rel v (markerValue τ)) (g : F.solves test v = true)
include hv g

/-- The residual of the actual value is zero near the marker. -/
theorem res_rel (hs : s ∈ Ioo 0 actual.marker) : rel (F.res v) (fun _ ↦ 0) := by
  have r := residualRel G.sound f.K f.t f.u hv (last_rel G f plain_sound) (whole_rel G f plain_sound)
    (solves_safe G g) f.red f.base
  rw [lift_res] at r
  refine G.congr r ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
  have half : y ≤ 1/2 := (hy.2.trans marker_half).le
  have w := actual.cert.turn.value_strip (Ioo_subset_Icc_self hy)
  have hx : ((y,τ,markerValue τ y) : Point) ∈ Station.rect :=
    ⟨⟨hy.1.le,time_domain.1,base_value.2.trans w.1⟩,⟨half,time_domain.2,w.2.trans value_top⟩⟩
  exact actual.cert.turn.vertical_zero hy (Station.safe_rect.safe hx)

/-- Both full vectors near the marker. -/
theorem full_rel (hs : s ∈ Ioo 0 actual.marker) :
    VecRel rel (F.fullQ v) (lift blueAt) ∧ VecRel rel (F.fullA v) (lift fullAt) := by
  have S := solves_safe G g
  have l := last_rel G f plain_sound
  have w := whole_rel G f plain_sound
  have near : ∀ᶠ y in 𝓝 s, fullQ (y,τ,markerValue τ y) = blueAt y ∧
      fullA (y,τ,markerValue τ y) = fullAt y := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    have half : y ≤ 1/2 := (hy.2.trans marker_half).le
    have w := actual.cert.turn.value_strip (Ioo_subset_Icc_self hy)
    have hx : ((y,τ,markerValue τ y) : Point) ∈ Station.rect :=
      ⟨⟨hy.1.le,time_domain.1,base_value.2.trans w.1⟩,⟨half,time_domain.2,w.2.trans value_top⟩⟩
    have safe := Station.safe_rect.safe hx
    exact ⟨(actual.cert.turn.marker_Q actual.cert.off hy safe).symm,
      (actual.cert.turn.marker_A actual.cert.off hy safe).symm⟩
  have move {a : Vec β} {A B : ℝ → Six} (h : VecRel rel a (lift A)) (e : A =ᶠ[𝓝 s] B) :
      VecRel rel a (lift B) :=
    ⟨G.congr h.empty (e.fun_comp Six.empty),G.congr h.single (e.fun_comp Six.single),
      G.congr h.val (e.fun_comp Six.val),G.congr h.l (e.fun_comp Six.l),
      G.congr h.tree (e.fun_comp Six.tree),G.congr h.ll (e.fun_comp Six.ll)⟩
  constructor
  · have r := fullRel G.sound f.K f.t f.u hv l w S
    rw [lift_full] at r
    exact move r (near.mono fun _ h ↦ h.1)
  have r := G.sound.vrestore f.K.y f.t hv (completeRel G.sound f.K f.t f.u hv l w S)
  rw [lift_complete] at r
  exact move r (near.mono fun _ h ↦ h.2)
end FrameProofs

/-! ## 5. The value at one marker, and its higher coefficients -/

/-- The table at any marker cell, computed and not supplied. -/
def tableAt (a : Num) : Table :=
  ⟨redOf coefC a timeC,lastOf coefC plainC (rawShapes a),wholeOf coefC plainC (rawShapes a)⟩

/-- `Cert.check` at a marker cell that need not be a decimal. `m` is a proven lower bound. -/
def valueCheck (a : Num) (m l r : ℤ) : Bool :=
  (tableAt a).check a && ((tableAt a).solves (pt m) && ((tableAt a).solves (pt l) &&
    ((tableAt a).solves (pt r) && (decide (((tableAt a).res baseCell (pt m)).cell.hi < 0) &&
      (decide (((tableAt a).res baseCell (pt l)).cell.hi < 0) &&
        (decide (0 < ((tableAt a).res baseCell (pt r)).cell.lo) &&
          decide (S31 ≤ m ∧ S31 ≤ l ∧ 5*l ≤ 13*S31 ∧ m ≤ r)))))))

theorem value_at {a : Num} {s : ℝ} (ha : Holds a s) (hs : s ∈ Ioo 0 actual.marker) {m l r : ℤ}
    (known : at31 m ≤ markerValue τ s) (ok : valueCheck a m l r = true) :
    Holds (⟨⟨l,r,true⟩⟩ : Num) (markerValue τ s) := by
  simp only [valueCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨tc,gm,gl,gr,sm,sl,sr,im,il,iu,mr⟩ := ok
  have half : s ≤ 1/2 := (hs.2.trans marker_half).le
  have f := (Table.sound ha (half.trans (by norm_num)) tc).1
  have v := actual.cert.turn.bracket_from (l := at31 l) (r := at31 r) hs half time_domain.2
    base_value.2 value_top known (at31_one im) ⟨at31_one il,at31_top iu⟩ (at31_mono mr)
    (Promoted.guard_neg (f.res base_value.1 (pt_sound _) gm) sm)
    (Promoted.guard_neg (f.res base_value.1 (pt_sound _) gl) sl)
    (Promoted.guard_pos (f.res base_value.1 (pt_sound _) gr) sr)
  exact ⟨rfl,(div_le_iff₀ (Compact.Cell.pos 31)).mp v.1.le,
    (le_div_iff₀ (Compact.Cell.pos 31)).mp v.2.le⟩

/-- The lower endpoint `baseLow` gives a lower bound at every interior marker. -/
theorem known_low {s : ℝ} (hs : s ∈ Ioo 0 actual.marker) : at31 baseLow ≤ markerValue τ s := by
  have b : Bound baseCell.cell (baseValue τ) := base_value.1
  exact ((div_le_iff₀ (Compact.Cell.pos 31)).mpr b.mem.1).trans
    (actual.cert.turn.value_strip (Ioo_subset_Icc_self hs)).1

def topFrame (a : Num) (j : ℕ) : Frame (Top j Num) := frameOf topCon (topVar a)

/-- The known coefficients, with the next one as the unknown. -/
def open_ {j : ℕ} (L : Ser (j+1) Num) : Top j Num := ⟨L,0,1⟩

def nextTest (a : Num) (j : ℕ) (L : Ser (j+1) Num) : Bool :=
  frameTest topCon (topVar (j := j) a) topTest &&
    ((topFrame a j).solves topTest (open_ L) && safeB ((topFrame a j).res (open_ L)).q)

/-- The next coefficient, `-p/q`. -/
def nextCo (a : Num) (j : ℕ) (L : Ser (j+1) Num) : Num :=
  (0-((topFrame a j).res (open_ L)).p)/((topFrame a j).res (open_ L)).q

theorem next_sound {a : Num} {s : ℝ} (ha : Holds a s) (hs : s ∈ Ioo 0 actual.marker) {j : ℕ}
    {L : Ser (j+1) Num} (hL : Taylor (j+1) s L (markerValue τ)) (ok : nextTest a j L = true) :
    Holds (nextCo a j L) (tay (markerValue τ) s (j+1)) := by
  simp only [nextTest,Bool.and_eq_true] at ok
  obtain ⟨ft,gs,gq⟩ := ok
  have G := topGerm j (tay (markerValue τ) s (j+1)) ha
  have f := frame_rel G hs ft
  have v : TopRel j (tay (markerValue τ) s (j+1)) s (open_ L) (markerValue τ) :=
    ⟨hL,0,1,(cellSound 31).zero,(cellSound 31).one,by ring⟩
  obtain ⟨p,q,hp,hq,e⟩ := (res_rel G f v gs hs).top
  have nz : q ≠ 0 := Promoted.guard_ne (safeB_iff.mp gq) hq
  rw [tay_const] at e
  have z : tay (markerValue τ) s (j+1) = (0-p)/q := by
    rw [eq_div_iff nz]
    linear_combination -e
  rw [z]
  exact (cellSound 31).div (safeB_iff.mp gq) ((cellSound 31).sub (cellSound 31).zero hp) hq

/-- All coefficients up to order `j`, from a value cell. -/
def jet (a v : Num) : (j : ℕ) → Ser (j+1) Num
  | 0 => ⟨[v]⟩
  | j+1 => ⟨(jet a v j).list ++ [nextCo a j (jet a v j)]⟩

def jetTest (a v : Num) : ℕ → Bool
  | 0 => true
  | j+1 => jetTest a v j && nextTest a j (jet a v j)

theorem jet_length (a v : Num) (j : ℕ) : (jet a v j).list.length = j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [jet,ih]

/-- At an interior marker, a value enclosure gives a Taylor enclosure through order `j` if `jetTest` passes. -/
theorem jet_sound {a v : Num} {s : ℝ} (ha : Holds a s) (hs : s ∈ Ioo 0 actual.marker)
    (hv : Holds v (markerValue τ s)) (j : ℕ) (ok : jetTest a v j = true) :
    Taylor (j+1) s (jet a v j) (markerValue τ) := by
  have an := actual.cert.turn.marker_analytic hs
  induction j with
  | zero =>
    refine ⟨an,fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    rw [tay_zero]
    exact hv
  | succ j ih =>
    simp only [jetTest,Bool.and_eq_true] at ok
    have T := ih ok.1
    have len := jet_length a v j
    refine ⟨an,fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l|rfl
    · have e : (jet a v (j+1)).co i = (jet a v j).co i := by
        simp only [Ser.co,jet,List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
      rw [e]
      exact T.2 i l
    have e : (jet a v (j+1)).co (j+1) = nextCo a j (jet a v j) := by
      simp [Ser.co,jet,List.getD_eq_getElem?_getD,len]
    rw [e]
    exact next_sound ha hs T ok.2

end
end Domino.Motif.Eight.Arith.Det
