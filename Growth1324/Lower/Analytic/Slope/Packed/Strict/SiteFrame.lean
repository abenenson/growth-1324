module

public import Growth1324.Lower.Analytic.Slope.Packed.Strict.StrictSeries
public import Growth1324.Lower.Analytic.Labels.Values.ValuesAtZero

/-! # The interval site in strict arithmetic, and the value series one order at a time

`Hom` says that two arithmetics agree on the operations, the constants, the marker and
the implications from passing tests to safety. Under the corresponding tests the formulas agree for the frame (`frame_hom`), residual (`res_hom`) and site with all
its data (`site_hom`). The guards are the interval ones, so no new guard is evaluated.

`orderS a j L` finds the coefficient of order `j+1` of the value series in strict arithmetic, from the first `j+1`
pairs of integers of `L`, comparing the result with the next pair. A missing entry gives `false`. `jet_strict` puts the
orders together. For good inputs, a matching first entry and passing tests, the interval series is the checked prefix of the list. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Strict
open Det Forest
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Two arithmetics that agree -/

structure GoodLocal (w : Local Num) : Prop where
  j : GoodNum w.j
  e : GoodNum w.e
  h : GoodNum w.h
  b : GoodNum w.b
  a : GoodNum w.a
  i : GoodNum w.i
  o : GoodNum w.o

theorem local_good {w : Local Num} {W : Local ℝ} (h : LocalRel (rel := Holds) w W) : GoodLocal w :=
  ⟨holds_good h.j,holds_good h.e,holds_good h.h,holds_good h.b,holds_good h.a,holds_good h.i,holds_good h.o⟩

section Homs
variable {α β : Type} [Ops α] [Ops β]

structure Hom (R : α → β → Prop) (safe : α → Prop) (cA : Num → α) (cB : Num → β) (vA : α) (vB : β) (test : β → Bool) :
    Prop where
  sound : Sound R safe
  con : ∀ {a}, GoodNum a → R (cA a) (cB a)
  var : R vA vB
  guard : ∀ {a b}, R a b → test b = true → safe a

structure FrameHom (R : α → β → Prop) (F : Frame α) (G : Frame β) : Prop where
  K : CoefRel (rel := R) F.K G.K
  t : R F.t G.t
  u : R F.u G.u
  base : R F.base G.base
  red : RedRel (rel := R) F.red G.red
  shapes : ShapesRel (rel := R) F.shapes G.shapes
  put : ∀ {w}, GoodLocal w → LocalRel (rel := R) (F.put w) (G.put w)

variable {R : α → β → Prop} {safe : α → Prop} {cA : Num → α} {cB : Num → β} {vA : α} {vB : β} {test : β → Bool}
  (h : Hom R safe cA cB vA vB test)
include h

theorem frame_hom (g : frameTest cB vB test = true) : FrameHom R (frameOf cA vA) (frameOf cB vB) := by
  simp only [frameTest,Bool.and_eq_true] at g
  obtain ⟨gx,gs,gg⟩ := g
  have H := h.sound
  have c := coef_sound
  have K : CoefRel (rel := R) (coefK cA) (coefK cB) :=
    ⟨h.con (holds_good c.x),h.con (holds_good c.y),h.con (holds_good c.c),h.con (holds_good c.d),h.con (holds_good c.a),
      h.con (holds_good c.i),h.con (holds_good c.o),h.con (holds_good c.h),h.con (holds_good c.b),h.con (holds_good c.ell),
      h.con (holds_good c.m)⟩
  have t : R (cA timeC) (cB timeC) := h.con (holds_good time_sound)
  have r : RedsRel R (redsK cA) (redsK cB) :=
    ⟨h.con (holds_good reds_sound.u),h.con (holds_good reds_sound.k),h.con (holds_good reds_sound.du),
      h.con (holds_good reds_sound.dk)⟩
  have gap := h.guard (gapRel H r h.var) gg
  exact {
    K := K
    t := t
    u := h.con (holds_good reds_sound.u)
    base := h.con (holds_good base_value.1)
    red := H.redRel K h.var t (h.guard K.x gx) (h.guard h.var gs)
    shapes := H.shapesRel K.y t (pureRel H r h.var gap) (cutRel H r h.var t gap)
    put := fun g ↦ ⟨h.con g.j,h.con g.e,h.con g.h,h.con g.b,h.con g.a,h.con g.i,h.con g.o⟩ }

variable {F : Frame α} {G : Frame β} (f : FrameHom R F G)
include f

theorem last_hom {w : Local Num} (g : GoodLocal w) : VecRel R (F.last w) (G.last w) :=
  h.sound.lastRel f.K (f.put g) f.shapes

theorem whole_hom {w : Local Num} (g : GoodLocal w) : VecRel R (F.whole w) (G.whole w) :=
  h.sound.wholeRel f.K (f.put g) f.shapes

variable {v : α} {w : β} (hv : R v w) (g : G.solves test w = true)
include hv g

theorem solves_hom : SolveSafe F.K safe F.t F.u v (F.last plainC) (F.whole plainC) := by
  simp only [Frame.solves,Bool.and_eq_true] at g
  obtain ⟨a,b,c,d⟩ := g
  have H := h.sound
  have l := last_hom h f (local_good plain_sound)
  have m := whole_hom h f (local_good plain_sound)
  have e := h.guard (simpleDenRel H f.K f.t f.u) a
  have p := simpleRel H f.K f.t f.u l.empty m.empty e
  exact ⟨e,h.guard (simpleDenRel H f.K f.t hv) b,h.guard (coupledRel H f.K f.t f.u p l.empty) c,
    h.guard (coupledRel H f.K f.t hv p l.empty) d⟩

theorem res_hom : R (F.res v) (G.res w) :=
  residualRel h.sound f.K f.t f.u hv (last_hom h f (local_good plain_sound)) (whole_hom h f (local_good plain_sound))
    (solves_hom h f hv g) f.red f.base

/-- The site with all its data. The anchors are cells that hold numbers. -/
theorem site_hom {N : Finset Forest} (n : Needs N) {b : Anchors Num}
    (hb : ∀ k, Near k → ∀ c, ∀ u ∈ N, GoodNum (b k c u)) :
    SiteRel (rel := R) N (F.site cA v b) (G.site cB w b) where
  needs := n
  K := f.K
  t := f.t
  red := f.red
  shapes := f.shapes
  fullA := h.sound.vrestore f.K.y f.t hv (completeRel h.sound f.K f.t f.u hv (last_hom h f (local_good plain_sound))
    (whole_hom h f (local_good plain_sound)) (solves_hom h f hv g))
  fullQ := fullRel h.sound f.K f.t f.u hv (last_hom h f (local_good plain_sound))
    (whole_hom h f (local_good plain_sound)) (solves_hom h f hv g)
  anchor k n c u hu := h.con (hb k n c u hu)
  lastTest c u _ := f.put (local_good (last_sound (u_reads c u)))
  gateTest d _ := f.put (local_good (last_sound (gate_reads d)))
  wholeTest k _ c u _ := f.put (local_good (whole_sound (label_reads k c u)))
  plain := f.put (local_good plain_sound)
end Homs

theorem serHom {n : ℕ} (pos : 0 < n) {a : Num} (g : GoodNum a) :
    Hom (RS (n := n)) (fun a ↦ (at' a.l 0).Safe) conS Det.con (varS a) (Det.var a) serTest where
  sound := serSound n
  con := conS_rel
  var := varS_rel g
  guard {a b} r t := by
    refine Cl.num_safe (good_at r.good 0) ?_
    rw [← r.co 0 pos]
    exact safeB_iff.mp t

theorem topHom (j : ℕ) {a : Num} (g : GoodNum a) :
    Hom (RT (j := j)) (fun a ↦ (at' a.l 0).Safe) topConS topCon (topVarS a) (topVar a) topTest where
  sound := topSoundS j
  con := topConS_rel
  var := topVarS_rel g
  guard {a b} r t := by
    refine Cl.num_safe (good_at r.good 0) ?_
    rw [← r.low 0 (Nat.succ_pos j)]
    exact safeB_iff.mp t

/-! ## 2. Literal lists -/

/-- The strict cells of a list of ends. Each number is evaluated. -/
def lits {R : Type} (L : List (ℤ × ℤ)) : (List Cl → R) → R :=
  List.rec (motive := fun _ ↦ (List Cl → R) → R) (fun k ↦ k [])
    (fun p _ ih k ↦ ofInts p.1 p.2 fun c ↦ ih fun l ↦ k (c :: l)) L

/-- The interval cells of a list of ends. -/
def litN (L : List (ℤ × ℤ)) : List Num := L.map fun p ↦ cell p.1 p.2

def Ord (L : List (ℤ × ℤ)) : Prop := ∀ p ∈ L, p.1 ≤ p.2

theorem lits_spec : ∀ {L : List (ℤ × ℤ)}, Ord L →
    ∃ l : List Cl, (∀ (R : Type) (k : List Cl → R), lits L k = k l) ∧ Good l ∧ litN L = l.map Cl.num
  | [],_ => ⟨[],fun _ _ ↦ rfl,good_nil,rfl⟩
  | p :: L,o => by
    obtain ⟨c,e,w,m⟩ := ofInts_gives (o p List.mem_cons_self)
    obtain ⟨l,e',g,m'⟩ := lits_spec (L := L) fun q hq ↦ o q (List.mem_cons_of_mem p hq)
    refine ⟨c :: l,fun R k ↦ ?_,good_cons w g,?_⟩
    · exact (e R fun c ↦ lits L fun l ↦ k (c :: l)).trans (e' R fun l ↦ k (c :: l))
    rw [List.map_cons,← m',← m]
    rfl

theorem at_num (l : List Cl) (i : ℕ) : (l.map Cl.num).getD i 0 = (at' l i).num := by
  rw [at',List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases l[i]? <;> rfl

/-- A literal series in both arithmetics, for any length. -/
theorem lits_rel (n : ℕ) {L : List (ℤ × ℤ)} (o : Ord L) :
    ∃ l : List Cl, (∀ (R : Type) (k : List Cl → R), lits L k = k l) ∧ RS (⟨l⟩ : SSer n) (⟨litN L⟩ : Ser n Num) := by
  obtain ⟨l,e,g,m⟩ := lits_spec o
  refine ⟨l,e,g,fun i _ ↦ ?_⟩
  change (litN L).getD i 0 = _
  rw [m,at_num]

/-! ## 3. One order of the value series -/

theorem zero_sub_num (x : Cl) : 0-x.num = (flip x).num := (sub_flip .zero x).trans (num_zero_add _)

/-- `-p/q` from the last place of the residual. -/
def lastC {R : Type} {j : ℕ} (x : STop j) (k : Cl → R) : R :=
  STop.rec (motive := fun _ ↦ R) (fun l q ↦ quot (flip (at' l (j+1))) q k) x

theorem lastC_gives {j : ℕ} {x : STop j} {y : Top j Num} (r : RT x y) (g : safeB y.q = true) :
    Gives (fun {_} ↦ lastC x) ((0-y.p)/y.q) := by
  obtain ⟨l,q⟩ := x
  have s : q.Safe := by
    refine Cl.num_safe r.wq ?_
    rw [← r.q]
    exact safeB_iff.mp g
  obtain ⟨c,e,w,m⟩ := quot_spec (flip_wf (good_at r.good (j+1))) r.wq s
  refine ⟨c,e,w,?_⟩
  rw [r.p,r.q,zero_sub_num]
  exact m

/-- The next entry of the list is present and has the two ends of `c`. -/
def sameP (c : Cl) (M : List (ℤ × ℤ)) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false (fun p _ _ ↦ decide (c.lo = p.1) && decide (c.hi = p.2)) M

theorem sameP_eq {c : Cl} {M : List (ℤ × ℤ)} (w : c.Wf) (h : sameP c M = true) :
    ∃ p, M.take 1 = [p] ∧ c.num = cell p.1 p.2 ∧ p.1 ≤ p.2 := by
  cases M with
  | nil => exact (Bool.false_ne_true h).elim
  | cons p M =>
    obtain ⟨l,u⟩ := (Bool.and_eq_true _ _).mp h
    have l := of_decide_eq_true l
    have u := of_decide_eq_true u
    exact ⟨p,rfl,by rw [Cl.num,l,u],by rw [← l,← u]; exact Cl.le w⟩

/-- The coefficient of order `j+1`, in strict arithmetic, from the first `j+1` entries of the list. -/
def orderS (a : Num) (j : ℕ) (L : List (ℤ × ℤ)) : Bool :=
  lits (L.take (j+1)) fun l ↦ lastC ((frameOf topConS (topVarS a)).res (⟨l,.pos unit unit⟩ : STop j)) fun c ↦
    sameP c (L.drop (j+1))

/-- For a good marker and inputs related by `RT`, the strict coefficient equals the interval one when `nextTest` passes. -/
theorem order_gives {a : Num} (ga : GoodNum a) {j : ℕ} {l : List Cl} {P : Ser (j+1) Num}
    (V : RT (⟨l,.pos unit unit⟩ : STop j) (open_ P)) (t : nextTest a j P = true) :
    Gives (fun {_} ↦ lastC ((frameOf topConS (topVarS a)).res (⟨l,.pos unit unit⟩ : STop j))) (nextCo a j P) := by
  obtain ⟨ft,t'⟩ := (Bool.and_eq_true _ _).mp t
  obtain ⟨gs,gq⟩ := (Bool.and_eq_true _ _).mp t'
  exact lastC_gives (res_hom (topHom j ga) (frame_hom (topHom j ga) ft) V gs) gq

/-- For a good marker and a prefix of ordered pairs, passing `nextTest` and `orderS` identifies the next pair with the interval coefficient. -/
theorem order_strict {a : Num} (ga : GoodNum a) {j : ℕ} {L : List (ℤ × ℤ)} (o : Ord (L.take (j+1)))
    (t : nextTest a j ⟨litN (L.take (j+1))⟩ = true) (h : orderS a j L = true) :
    ∃ p, (L.drop (j+1)).take 1 = [p] ∧ nextCo a j ⟨litN (L.take (j+1))⟩ = cell p.1 p.2 ∧ p.1 ≤ p.2 := by
  obtain ⟨l,e,g,n⟩ := lits_spec o
  have V : RT (⟨l,.pos unit unit⟩ : STop j) (open_ (⟨litN (L.take (j+1))⟩ : Ser (j+1) Num)) := by
    refine ⟨g,fun i _ ↦ ?_,?_,le_refl unit,one_num.symm⟩
    · change (litN (L.take (j+1))).getD i 0 = _
      rw [n,at_num]
    have len : l.length ≤ j+1 := by
      have s := congrArg List.length n
      rw [litN,List.length_map,List.length_map] at s
      rw [← s]
      exact List.length_take_le _ _
    change (0 : Num) = (at' l (j+1)).num
    rw [at',List.getD_eq_getElem?_getD,List.getElem?_eq_none len]
    rfl
  obtain ⟨c,e',w,m⟩ := order_gives ga V t
  have s : orderS a j L = sameP c (L.drop (j+1)) :=
    (e Bool fun l ↦ lastC ((frameOf topConS (topVarS a)).res (⟨l,.pos unit unit⟩ : STop j)) fun c ↦
      sameP c (L.drop (j+1))).trans (e' Bool fun c ↦ sameP c (L.drop (j+1)))
  obtain ⟨p,hp,q,le⟩ := sameP_eq w (s.symm.trans h)
  exact ⟨p,hp,m.trans q,le⟩

/-- For good marker and initial cells, a matching first entry and passing tests through order `k`, the series equals the first `k+1` literal cells. -/
theorem jet_strict {a v : Num} {L : List (ℤ × ℤ)} (ga : GoodNum a) (gv : GoodNum v) (first : litN (L.take 1) = [v])
    (k : ℕ) (t : jetTest a v k = true) (h : ∀ j < k, orderS a j L = true) :
    jet a v k = ⟨litN (L.take (k+1))⟩ ∧ Ord (L.take (k+1)) := by
  induction k with
  | zero =>
    refine ⟨congrArg Ser.mk first.symm,fun p hp ↦ ?_⟩
    have m : cell p.1 p.2 ∈ litN (L.take 1) := List.mem_map.mpr ⟨p,hp,rfl⟩
    rw [first] at m
    have e : cell p.1 p.2 = v := List.mem_singleton.mp m
    have g := gv.2
    rw [← e] at g
    exact g
  | succ k ih =>
    simp only [jetTest,Bool.and_eq_true] at t
    obtain ⟨e,o⟩ := ih t.1 fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have t₂ := t.2
    rw [e] at t₂
    obtain ⟨p,hp,n,le⟩ := order_strict ga o t₂ (h k (Nat.lt_succ_self k))
    have s : L.take (k+1+1) = L.take (k+1) ++ [p] := by rw [List.take_add,hp]
    have q : jet a v (k+1) = ⟨litN (L.take (k+1)) ++ [cell p.1 p.2]⟩ :=
      congrArg₂ (fun l x ↦ Ser.mk (l ++ [x])) (congrArg Ser.list e) ((congrArg (nextCo a k) e).trans n)
    refine ⟨?_,?_⟩
    · rw [s,litN,List.map_append]
      exact q
    rw [s]
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact o x hx
    rw [List.mem_singleton.mp hx]
    exact le

/-- Orders `i+1` to `i+m` in one Boolean. -/
def ordersS (a : Num) (L : List (ℤ × ℤ)) (i : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ Bool) true fun m ih ↦ ih && orderS a (i+m) L

theorem ordersS_iff {a : Num} {L : List (ℤ × ℤ)} {i m : ℕ} (h : ordersS a L i m = true) :
    ∀ j, i ≤ j → j < i+m → orderS a j L = true := by
  induction m with
  | zero => exact fun j l u ↦ absurd u (by omega)
  | succ m ih =>
    obtain ⟨x,y⟩ := (Bool.and_eq_true _ _).mp h
    intro j l u
    rcases Nat.lt_or_eq_of_le (show j ≤ i+m by omega) with lt|rfl
    · exact ih x j l lt
    exact y

end
end Domino.Motif.Eight.Arith.Strict
