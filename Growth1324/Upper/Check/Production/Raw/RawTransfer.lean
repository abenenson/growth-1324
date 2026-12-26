import Growth1324.Upper.Check.Production.Raw.RawTests

/-! Transfer the raw checks group by group along the pins, then combine them with `Later` in `evidence_of_raw`. -/

namespace RawJoin
open Assembly Sharded PayTab Graph.Binding
open Contour (State Site enter finish advance start suffix)
open ContourParts (Directory hit entry)
open Folded.Order (Book Tree Plan ao)
open Folded.Order.Arithmetic (positiveOK squareRoom)

/-! ### One tier: matrices, basis, constants, header -/

/-- The parts of a sheet that `Core` leaves out. -/
structure Rest (c : Core) where
  pack : Plan
  a : Col c.k → ℤ
  X : Signed.Reserve 16796 → Lane c.r c.k → ℤ
  word : Fin 16796 → ℕ
  w : ℕ
  table : Vector (RowSource.Row c.m c.t) (16796*8)
  basis : BasisZ.Tables 16796 c.l

def Core.fill (c : Core) (e : Rest c) : Gauge.Sheet :=
  ⟨c.k,c.r,c.m,c.l,c.pick,c.idx,e.pack,c.A,c.H,c.Z,e.a,c.dual,c.z,e.X,e.word,c.t,e.w,c.c,
    e.table,e.basis⟩

/-- Pointwise pins determine the shared part of the sheet. -/
theorem CorePins.rebuild {s : Gauge.Sheet} {c : Core} (h : CorePins s c) :
    ∃ e, c.fill e = s := by
  obtain ⟨k,r,m,l,t,z,pick,idx,A,H,Z,dual,cc⟩ := h
  rcases s with ⟨k1,r1,m1,l1,pick1,idx1,pack,A1,H1,Z1,a,dual1,z1,X,word,t1,w,c1,table,basis⟩
  rcases c with ⟨k2,r2,m2,l2,t2,z2,pick2,idx2,A2,H2,Z2,dual2,c2⟩
  dsimp only at k r m l t z
  subst k r m l t z
  obtain rfl : pick1 = pick2 := DFunLike.ext _ _ pick
  obtain rfl : idx1 = idx2 := Equiv.ext fun j => (lane_id _).symm.trans (idx j)
  obtain rfl : A1 = A2 := funext₂ A
  obtain rfl : H1 = H2 := funext₂ H
  obtain rfl : Z1 = Z2 := funext₂ Z
  obtain rfl : dual1 = dual2 := funext dual
  obtain rfl : c1 = c2 := funext₂ cc
  exact ⟨⟨pack,a,X,word,w,table,basis⟩,rfl⟩

theorem BasisPins.eq {l : ℕ} {a b : BasisZ.Tables 16796 l} (h : BasisPins rfl a b) : a = b := by
  obtain ⟨f,r,x,y,F,R,X,Y⟩ := h
  rcases a with ⟨f1,r1,x1,y1,F1,R1,X1,Y1⟩
  rcases b with ⟨f2,r2,x2,y2,F2,R2,X2,Y2⟩
  dsimp only at f r x y
  subst f r x y
  obtain rfl : F1 = F2 := funext₂ fun i j => funext (F i j)
  obtain rfl : R1 = R2 := funext₂ fun i j => funext (R i j)
  obtain rfl : X1 = X2 := funext₂ fun i j => funext (X i j)
  obtain rfl : Y1 = Y2 := funext₂ fun i j => funext (Y i j)
  rfl

theorem basis_check {l l' : ℕ} {h : l = l'} {a : BasisZ.Tables 16796 l}
    {b : BasisZ.Tables 16796 l'} (e : BasisPins h a b) (C : PayShare.Columns) :
    BasisZ.check a C = BasisZ.check b C := by
  subst h
  rw [e.eq]

theorem basis_extra {l l' : ℕ} {h : l = l'} {a : BasisZ.Tables 16796 l}
    {b : BasisZ.Tables 16796 l'} (e : BasisPins h a b) (q : ExactGap.Weights) (δ : ℕ) :
    ExtraZ.siteOK SiteIndex.numbering q a δ = ExtraZ.siteOK SiteIndex.numbering q b δ := by
  subst h
  rw [e.eq]

theorem cells_of {s : Gauge.Sheet} {c : Core} (h : CorePins s c) (M : Mat)
    (ok : SliceGuard.Runs (matOK c.tier M)) :
    SliceGuard.Runs (matOK (RowSource.tier (Gauge.deck s)) M) := by
  obtain ⟨e,rfl⟩ := h.rebuild
  exact ok

/-- The tier fields that `Core` leaves out, with arbitrary values. -/
structure Wild (c : Core) where
  pack : Plan
  a : Col c.k → ℤ
  X : Signed.Reserve 16796 → Lane c.r c.k → ℤ
  R : Lane c.r c.k → Signed.Reserve 16796 → Folded.Order.Arithmetic.Slice
  S : Lane c.r c.k → Signed.Reserve 16796 → Folded.Order.Arithmetic.Boundary
  word : Fin 16796 → ℕ
  w : ℕ
  rows : Signed.Reserve 16796 → Folded.Order.Arithmetic.BudgetRow
  extra : Signed.Reserve 16796 → Fin c.l → ℚ
  major : Signed.Reserve 16796 → Fin c.l → ℚ

abbrev Core.any (c : Core) (x : Wild c) : Tier 16796 :=
  ⟨c.k,c.r,c.m,c.l,c.pick,c.idx,x.pack,c.A,c.H,c.Z,x.a,c.dual,c.z,x.X,x.R,x.S,x.word,c.t,x.w,
    c.c,x.rows,x.extra,x.major⟩

/-- The fields of a tier that `Core` leaves out. -/
def Core.wild (c : Core) : Wild c :=
  let D := c.tier
  ⟨D.pack,D.a,D.X,D.R,D.S,D.word,D.w,D.rows,D.extra,D.major⟩

def Rest.wild {c : Core} (e : Rest c) : Wild c :=
  let D := RowSource.tier (Gauge.deck (c.fill e))
  ⟨D.pack,D.a,D.X,D.R,D.S,D.word,D.w,D.rows,D.extra,D.major⟩

/-- The block test does not read the omitted fields. -/
theorem block_any {c : Core} (x y : Wild c) (r g a e : ℕ) (R : Fin 8 → Fin c.l → FreeRound.Vec)
    (F : Fin 8 → Fin c.l → Coefficient.Row) (t : ℕ) (wc : ℤ) (cap : Col c.k ⊕ Unit ⊕ Fin c.l → ℤ)
    (C : Fin 8 → Col c.k ⊕ Unit ⊕ Fin c.l → ℤ) (u b : ℕ) (H : Col c.k → ℤ)
    (P : Coefficient.Policy) :
    BlockZ.ready (c.any x) ⟨r,g,a,e,R,F⟩ ⟨t,wc,cap,C,u,b,H⟩ P =
      BlockZ.ready (c.any y) ⟨r,g,a,e,R,F⟩ ⟨t,wc,cap,C,u,b,H⟩ P := rfl

theorem inverse_any {c : Core} (x : Wild c) (h f : ℕ) (G : Fin 8 → Fin c.l → FreeRound.Vec)
    (inv : Fin 26 → Option (Fin c.k)) :
    ReadZ.inverse (c.any x) ⟨h,f,G,inv⟩ =
      decide (∀ (i : Fin 26) (j : Fin c.k), inv i = some j ↔ i = c.pick j) := by
  unfold ReadZ.inverse
  exact decide_eq_decide.mpr ⟨fun h => h,fun h => h⟩

/-- The read test does not read the omitted fields. -/
theorem read_any {c : Core} (x y : Wild c) (r g a e : ℕ) (R : Fin 8 → Fin c.l → FreeRound.Vec)
    (F : Fin 8 → Fin c.l → Coefficient.Row) (h f : ℕ) (G : Fin 8 → Fin c.l → FreeRound.Vec)
    (inv : Fin 26 → Option (Fin c.k)) (t : ℕ) (wc : ℤ) (cap : Col c.k ⊕ Unit ⊕ Fin c.l → ℤ)
    (C : Fin 8 → Col c.k ⊕ Unit ⊕ Fin c.l → ℤ) (u b : ℕ) (H : Col c.k → ℤ) (wt : ℕ) (ww : ℤ)
    (wC : Fin 8 → Fin c.k ⊕ Fin c.l → ℤ) (m : Bool) :
    ReadZ.ready (c.any x) ⟨r,g,a,e,R,F⟩ ⟨h,f,G,inv⟩ ⟨t,wc,cap,C,u,b,H⟩ ⟨wt,ww,wC⟩ m =
      ReadZ.ready (c.any y) ⟨r,g,a,e,R,F⟩ ⟨h,f,G,inv⟩ ⟨t,wc,cap,C,u,b,H⟩ ⟨wt,ww,wC⟩ m := by
  refine congrArg₂ and (congrArg₂ and (decide_eq_decide.mpr Iff.rfl)
    ((inverse_any x h f G inv).trans (inverse_any y h f G inv).symm)) ?_
  cases m with
  | false => rfl
  | true =>
    have a : ReadZ.coeff (c.any x) ⟨h,f,G,inv⟩ = ReadZ.coeff (c.any y) ⟨h,f,G,inv⟩ := rfl
    have b : ReadZ.caps (c.any x) ⟨t,wc,cap,C,u,b,H⟩ = ReadZ.caps (c.any y) ⟨t,wc,cap,C,u,b,H⟩ :=
      rfl
    exact congrArg PayCheck.every (funext fun r => congrArg₂ and
      (congrArg (BlockZ.colOK wt (wC r)) (congrFun a r))
      (congrArg₂ (fun A B => ReadZ.room wt h A ww B) (congrFun b r) (congrFun a r)))

/-- The shared block and read test of one tier, on the packet side. -/
def sideTest (s : Gauge.Sheet) (y : Gauge.Layout s) (P : Coefficient.Policy) : Bool :=
  BlockZ.ready (RowSource.tier (Gauge.deck s)) (Unified.data (Gauge.side s y)) y.constants P &&
    ReadZ.ready (RowSource.tier (Gauge.deck s)) (Unified.data (Gauge.side s y))
      (Gauge.side s y).readLayout y.constants y.words y.mode

theorem side_eq {s : Gauge.Sheet} {y : Gauge.Layout s} {c : Core} {w : Side c}
    {T : BasisZ.Tables 16796 c.l} (h : CorePins s c) (g : SidePins s y c w h)
    (b : BasisPins h.l s.basis T) (P : Coefficient.Policy) :
    sideTest s y P = w.check T P := by
  obtain ⟨e,rfl⟩ := h.rebuild
  obtain rfl : e.basis = T := b.eq
  obtain ⟨hr,hg,ha,hh,hi,ht,hwc,hcap,hC,hu,hb,hH,hwt,hww,hwC,hm⟩ := g
  rcases y with ⟨r1,g1,a1,h1,inv1,⟨t1,wc1,cap1,C1,u1,b1,H1⟩,⟨wt1,ww1,wC1⟩,m1⟩
  rcases w with ⟨r2,g2,a2,h2,inv2,⟨t2,wc2,cap2,C2,u2,b2,H2⟩,⟨wt2,ww2,wC2⟩,m2⟩
  dsimp only at hr hg ha hh ht hwc hu hb hwt hww hm
  subst hr hg ha hh ht hwc hu hb hwt hww hm
  obtain rfl : inv1 = inv2 := funext fun i => by
    refine Eq.trans ?_ (hi i)
    change inv1 i = (inv1 i).map (fun j => j)
    exact (congrFun Option.map_id _).symm
  obtain rfl : cap1 = cap2 := funext fun j => (hcap j).trans (congrArg cap2 (key_id j))
  obtain rfl : C1 = C2 := funext₂ fun i j => (hC i j).trans (congrArg (C2 i) (key_id j))
  obtain rfl : H1 = H2 := funext hH
  obtain rfl : wC1 = wC2 := funext₂ fun i j => (hwC i j).trans (congrArg (wC2 i) (wide_id j))
  exact congrArg₂ and
    (block_any e.wild c.wild r1 g1 a1 e.basis.σR e.basis.R _ t1 wc1 cap1 C1 u1 b1 H1 P)
    (read_any e.wild c.wild r1 g1 a1 e.basis.σR e.basis.R _ h1 e.basis.σF e.basis.F inv1 t1 wc1
      cap1 C1 u1 b1 H1 wt1 ww1 wC1 m1)

/-- Two plans that agree on the numbers and on the modes below `8 w`. -/
structure PlanPins (P Q : Plan) : Prop where
  a : P.a = Q.a
  w : P.w = Q.w
  bias : P.bias = Q.bias
  modes : ∀ j, j < Q.w*8 → P.modes j = Q.modes j
  offsets : P.offsets = Q.offsets
  mask : P.mask = Q.mask
  zero : P.zero = Q.zero
  root : P.root = Q.root

theorem PlanPins.rootOK {P Q : Plan} (h : PlanPins P Q) (ok : Fused.rootOK Q = true) :
    Fused.rootOK P = true := by
  obtain ⟨a,w,bias,modes,offsets,mask,zero,root⟩ := h
  rcases P with ⟨a1,w1,b1,m1,o1,k1,z1,r1,c1⟩
  rcases Q with ⟨a2,w2,b2,m2,o2,k2,z2,r2,c2⟩
  dsimp only at a w bias offsets mask zero root modes
  subst a w bias offsets mask zero root
  have e : Packed.pack (30+a1) (w1*7+w1) (fun j => Packed.delta 30 (m1 j)) =
      Packed.pack (30+a1) (w1*7+w1) (fun j => Packed.delta 30 (m2 j)) :=
    Packed.pack_eq fun j hj => congrArg _ (modes j (by omega))
  unfold Fused.rootOK Folded.Order.offsetsOK Folded.Order.width at ok ⊢
  dsimp only at ok ⊢
  rw [e]
  exact ok

theorem PlanPins.startOK {P Q : Plan} (h : PlanPins P Q) {B B' : Book} {l : ℕ}
    {m : Packed.Mode} {F G : Signed.Reserve 16796 → ℤ} (q : B.q ao = B'.q ao)
    (f : ∀ r, F (r,rim) = G (r,rim))
    (ok : Fused.startOK Q SiteIndex.numbering B' l m G = true) :
    Fused.startOK P SiteIndex.numbering B l m F = true := by
  obtain ⟨a,w,bias,modes,offsets,mask,zero,root⟩ := h
  rcases P with ⟨a1,w1,b1,m1,o1,k1,z1,r1,c1⟩
  rcases Q with ⟨a2,w2,b2,m2,o2,k2,z2,r2,c2⟩
  dsimp only at a w bias offsets mask zero root modes
  subst a w bias offsets mask zero root
  unfold Fused.startOK at ok ⊢
  rw [decide_eq_true_eq] at ok ⊢
  obtain ⟨lt,mode,start⟩ := ok
  have y : Folded.Order.Y8 SiteIndex.numbering F ao = Folded.Order.Y8 SiteIndex.numbering G ao :=
    funext f
  refine ⟨lt,fun r => ?_,fun r => ?_⟩
  · refine (modes _ ?_).trans (mode r)
    change w1*r.val+l < w1*8
    have hr := r.isLt
    change l < w1 at lt
    have := Nat.mul_le_mul_left w1 (show r.val+1 ≤ 8 by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  · rw [q,y]
    exact start r

theorem head_of {s : Gauge.Sheet} {c : Core} {H : Head c} (h : CorePins s c)
    (g : HeadPins s c H h) {B B' : Book} (q : B.q ao = B'.q ao) (ok : H.check B' = true) :
    BoundaryParts.header SiteIndex.numbering B (RowSource.tier (Gauge.deck s)) = true := by
  obtain ⟨e,rfl⟩ := h.rebuild
  have plan : PlanPins e.pack H.plan :=
    ⟨g.a,g.w,g.bias,g.modes,g.offsets,g.mask,g.zero,g.root⟩
  unfold Head.check at ok
  rw [decide_eq_true_eq] at ok
  obtain ⟨root,pos,dim,near,up,room,square⟩ := ok
  unfold BoundaryParts.header
  apply decide_eq_true
  refine ⟨plan.rootOK root,?_,dim,fun l => ?_,?_,.inr ⟨?_,?_⟩⟩
  · rw [show (RowSource.tier (Gauge.deck (c.fill e))).a = H.scale from funext g.scale]
    exact pos
  · refine plan.startOK q (fun r => ?_) (near l)
    exact (congrArg (fun z => Folded.Order.Arithmetic.result z 60)
      (RowSource.physical (Gauge.deck (c.fill e)) (r,rim) l).1).trans (g.near l r)
  · refine plan.startOK q (fun r => ?_) up
    exact g.up r
  · exact lt_of_lt_of_eq room g.w.symm
  · change squareRoom (30+e.pack.a) c.m e.w = true
    rw [show e.pack.a = H.a from g.a,show e.w = H.room from g.room]
    exact square

/-! ### Copies -/

/-- The pins fix all of `Move` but the copies. -/
theorem MovePins.eq {x y : Unified.Move} (h : MovePins x y) :
    ∃ d l, x = ⟨y.m,y.layout,y.z,d,l⟩ := by
  obtain ⟨m,hh,hg,he,hb,hH,hV,hk,hp,hc,ht,hbb,hC,hz⟩ := h
  rcases x with ⟨m1,⟨h1,g1,e1,be1,H1,V1,k1,p1,c1,t1,b1,C1⟩,z1,d1,l1⟩
  rcases y with ⟨m2,⟨h2,g2,e2,be2,H2,V2,k2,p2,c2,t2,b2,C2⟩,z2,d2,l2⟩
  dsimp only at m hh hg he hb hk ht hbb
  subst m hh hg he hb hk ht hbb
  obtain rfl : H1 = H2 := funext₂ hH
  obtain rfl : V1 = V2 := funext hV
  obtain rfl : p1 = p2 := DFunLike.ext _ _ hp
  obtain rfl : c1 = c2 := funext hc
  obtain rfl : C1 = C2 := funext hC
  obtain rfl : z1 = z2 := funext₂ hz
  exact ⟨d1,l1,rfl⟩

/-- The site test does not read the copies of the transfer. -/
theorem transfer_any (P : Coefficient.Policy) (m : ℕ) (A : Fin m → Coefficient.Row)
    (V : Coefficient.Row) (z : Fin 16796 → Fin m → ℚ) (d d' : ℕ → ℕ → ℚ) (l l' : ℕ → ℚ)
    (f : Coefficient.Row) (i : Fin 16796) :
    BoundaryParts.transferAt P ⟨m,A,V,z,d,l⟩ f i =
      BoundaryParts.transferAt P ⟨m,A,V,z,d',l'⟩ f i := decide_eq_decide.mpr Iff.rfl

/-- With the other transfer fields fixed, changing the destination and label functions preserves `compareZ`. -/
theorem compare_any (P : Coefficient.Policy) (m : ℕ) (A : Fin m → Coefficient.Row)
    (V : Coefficient.Row) (z : Fin 16796 → Fin m → ℚ) (d d' : ℕ → ℕ → ℚ) (l l' : ℕ → ℚ)
    (D : CopyZ.Layout m) (v : FreeRound.Vec) (G : ℤ) (o : Option FreeRound.Vec) :
    CopyZ.compareZ P (⟨m,A,V,z,d,l⟩ : Coefficient.Transfer 16796) D v G o =
      CopyZ.compareZ P (⟨m,A,V,z,d',l'⟩ : Coefficient.Transfer 16796) D v G o := by
  cases o <;> rfl

/-! ### Graph checks -/

section Graph
variable {d : Tables} {p : Mask.Plan} {T : Bank} (h : GraphPins d p T)
include h

theorem GraphPins.used {b s : ℕ} : Mask.Used p b s ↔ Mask.Used T.plan b s :=
  and_congr_right fun hb => by rw [h.linked.use b hb]; rfl

theorem GraphPins.coarse {b : ℕ} (hb : b < 392348) : p.coarse b = T.plan.coarse b :=
  h.linked.coarse b hb

theorem GraphPins.usc {b : ℕ} (hb : b < 392348) : p.usc b = T.plan.usc b :=
  h.linked.usc b hb

theorem GraphPins.required {c : Bool} {b s : ℕ} :
    Mask.Required p c b s ↔ Mask.Required T.plan c b s := by
  unfold Mask.Required
  rw [h.used]
  refine and_congr_right fun u => ?_
  rw [h.coarse u.1,h.usc u.1]

theorem GraphPins.ended {c : Bool} {l : ℕ} : Mask.Ended p c l ↔ Mask.Ended T.plan c l :=
  and_congr_right fun hl => by rw [h.lab l hl]; rfl

theorem GraphPins.need {c : Bool} {x : ℤ} : Mask.need p c x = Mask.need T.plan c x := by
  unfold Mask.need
  dsimp only
  simp only [h.ended,h.required]

theorem GraphPins.requested {i : Fin 392348} {s : Fin 8} :
    CopyZ.requested p i s ↔ CopyZ.requested T.plan i s := by
  unfold CopyZ.requested
  rw [h.used,h.coarse i.isLt,h.usc i.isLt]

theorem GraphPins.marked {l : Fin 6919} : CopyZ.marked p l ↔ CopyZ.marked T.plan l := by
  unfold CopyZ.marked
  rw [h.lab l.val (by omega)]
  rfl

theorem GraphPins.seed : (fun i => PayShard.seedAt d p (PayShard.code i)) =
    fun i => PayShard.seedAt T.graph T.plan (PayShard.code i) := by
  funext i
  unfold PayShard.seedAt PayShard.direct
  rw [h.agree.fetchBlock_eq]
  simp only [h.need]

theorem GraphPins.key : shardOK (keyOK d) = shardOK (keyOK T.graph) :=
  congrArg shardOK h.agree.keyOK_eq

theorem GraphPins.block {b : ℕ} :
    Mask.blockOK T.graph p false b = Mask.blockOK T.graph T.plan false b := by
  by_cases hb : b < 392348
  · unfold Mask.blockOK Mask.slotOK
    simp only [h.need,h.linked.use b hb,h.usc hb,h.coarse hb]
    rfl
  · have none : fetchRow T.graph b = none := by unfold fetchRow; rw [ite_eq_right hb]
    unfold Mask.blockOK
    rw [none]

theorem GraphPins.part : Mask.part d p false = Mask.part T.graph T.plan false := by
  rw [h.agree.part_eq]
  funext j
  unfold Mask.part
  rw [show Mask.blockOK T.graph p false = Mask.blockOK T.graph T.plan false from
    funext fun _ => h.block]

end Graph

/-! ### The contour path -/

/-- Two books agree at every state of the directory. -/
structure SameBook (d : Directory) (B B' : Book) : Prop where
  q : ∀ s, hit d s = true → B.q s = B'.q s
  g : ∀ s, hit d s = true → B.g s = B'.g s
  phi : ∀ i, B.phi i = B'.phi i
  suffix : ∀ s : State, B.H (suffix s.val) = B'.H (suffix s.val)
  old : ∀ s, (B.expiry s).map B.H = (B'.expiry s).map B'.H
  nil : B.H [] = B'.H []
  keys : ∀ s, ContourBinding.keysOK B s = ContourBinding.keysOK B' s

section Path
variable {d : Directory} {B B' : Book} (h : SameBook d B B')
include h

theorem SameBook.expected {s : State} (hs : hit d s = true)
    (hc : hit d (enter (finish s)) = true) :
    Folded.Order.expected B s = Folded.Order.expected B' s := by
  unfold Folded.Order.expected
  simp only [h.q s hs,h.g s hs,h.g _ hc,h.suffix,h.old,h.phi]

theorem SameBook.test (first : hit d (enter start) = true) {i : ℕ} (hi : i < d.size)
    (a : ContourParts.Frame) : ContourParts.test B d i a = ContourParts.test B' d i a := by
  by_cases e : entry d i a.state = true
  · have t := e
    rw [entry,decide_eq_true_eq] at t
    obtain ⟨rank,read,_,close⟩ := t
    have here : hit d a.state = true := decide_eq_true ⟨rank ▸ hi,rank ▸ read⟩
    have x := h.expected here close
    unfold ContourParts.test ContourParts.edge ContourParts.fits ContourBinding.rowOK
    rw [x,h.q _ here,h.q _ first,h.keys]
  · unfold ContourParts.test
    rw [Bool.eq_false_iff.mpr e,Bool.and_false,Bool.and_false]

theorem SameBook.run (first : hit d (enter start) = true) {n i : ℕ} (hi : i+n ≤ d.size)
    (k : ContourParts.Cursor) : ContourParts.run B d n i k = ContourParts.run B' d n i k := by
  induction n generalizing i k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | nil => rfl
    | cons a k =>
      rw [ContourParts.run,ContourParts.run,h.test first (by omega),ih (by omega)]

theorem SameBook.chain (first : hit d (enter start) = true) {cap i : ℕ}
    {k : ContourParts.Cursor} {ns : List ℕ} (c : ContourParts.Chain B' d cap i k ns) :
    ContourParts.Chain B d cap i k ns := by
  induction c with
  | done => exact .done
  | link s _ ih =>
    obtain ⟨⟨a,b,c⟩,r⟩ := ContourParts.slice_iff.mp s
    exact .link (ContourParts.slice_iff.mpr ⟨⟨a,b,c⟩,(h.run first c _).trans r⟩) ih

theorem SameBook.receipts {T : Tree} {cap : ℕ} {ns : List ℕ}
    (r : ContourParts.Receipts B' T d cap ns) : ContourParts.Receipts B T d cap ns := by
  have b := r.base
  unfold ContourParts.header at b
  obtain ⟨price,first⟩ := Bool.and_eq_true_iff.mp b
  refine ⟨?_,h.chain first r.chain⟩
  unfold ContourParts.header
  rw [h.nil,price,first]
  rfl

end Path

/-- An accepted path visits every state, so the directory contains every state. -/
theorem hits {B : Book} {T : Tree} {d : Directory} {cap : ℕ} {ns : List ℕ}
    (r : ContourParts.Receipts B T d cap ns) (s : State) : hit d s = true := by
  obtain ⟨_,_,_,ids,len⟩ := (ContourParts.chain_sound r.chain).1
  rw [ContourParts.begin_states] at ids len
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp
    (Folded.Order.cover (ContourBinding.accepted (ContourParts.sound r)).1 s)
  have e := ids j
  rw [entry,decide_eq_true_eq] at e
  have lt := j.isLt
  exact decide_eq_true ⟨e.1 ▸ (by omega),e.1 ▸ e.2.1⟩

/-! ### All groups -/

section Packet
variable {p : Gauge.Packet} {T : Bank} (h : Pins p T)
include h

theorem Pins.price {w : Graph.Word} (hw : w ∈ Graph.codes) : p.h w = T.h w := by
  obtain ⟨i,rfl⟩ := (PayShard.exactCodes w).mp hw
  exact h.h i

theorem Pins.feature (i : Site) : p.features i = T.features (SiteIndex.rank i).val := by
  rw [← h.features,SiteIndex.unrankRank]

theorem Pins.read {w : Graph.Word} (hw : w ∈ Graph.codes) :
    ContourBinding.extend (fun w => (p.h w).toNat) w =
      ContourBinding.extend (fun w => (T.h w).toNat) w :=
  (ContourBinding.on_graph _ hw).trans
    ((congrArg Int.toNat (h.price hw)).trans
      (ContourBinding.on_graph (fun w => (T.h w).toNat) hw).symm)

theorem Pins.stack (s : State) :
    ContourBinding.extend (fun w => (p.h w).toNat) (suffix s.val) =
      ContourBinding.extend (fun w => (T.h w).toNat) (suffix s.val) :=
  (ContourBinding.on_stack _ s).trans
    ((congrArg Int.toNat (h.price (ContourBinding.current_member s))).trans
      (ContourBinding.on_stack (fun w => (T.h w).toNat) s).symm)

theorem Pins.oldest (s : State) :
    (ContourBinding.oldest s.val).map (ContourBinding.extend fun w => (p.h w).toNat) =
      (ContourBinding.oldest s.val).map (ContourBinding.extend fun w => (T.h w).toNat) := by
  have m := fun w => ContourBinding.oldest_member (v := w) s
  revert m
  cases ContourBinding.oldest s.val with
  | none => exact fun _ => rfl
  | some w => exact fun m => congrArg some (h.read (m w rfl).1)

theorem Pins.book : SameBook T.dir (GlobalCheck.book (Gauge.input p).data) T.book where
  q s hs := congrArg Fin.val (h.q s hs)
  g := h.gauge
  phi := h.feature
  suffix := h.stack
  old := h.oldest
  nil := h.read PayCheck.empty_code
  keys s := (ContourBinding.keys_constructed _ _ s).trans
    (ContourBinding.keys_constructed _ _ s).symm

theorem Pins.path (r : ContourParts.Receipts T.book T.tree T.dir T.cc T.ns) :
    ContourParts.PacketReceipts (Gauge.input p) T.dir T.cc T.ns := by
  apply (ContourParts.packet_iff _).mpr
  change ContourParts.Receipts (GlobalCheck.book (Gauge.input p).data) p.tree T.dir T.cc T.ns
  rw [h.tree]
  exact h.book.receipts r

theorem Pins.weights (all : ∀ s, hit T.dir s = true) : p.q = T.q :=
  funext fun s => h.q s (all s)

theorem Pins.policyEq (t : Bool) : p.policy t = T.policy t := by
  have a := h.width t
  have b := h.offset t
  generalize p.policy t = P at a b
  generalize T.policy t = Q at a b
  cases P
  cases Q
  dsimp only at a b
  subst a b
  rfl

theorem Pins.ready (r : RawReady T) : Ready (Gauge.input p) (T.cache p) := by
  refine ⟨fun j => ?_,fun t => cells_of (h.core t) _ (r.cells t)⟩
  have e : rowOK (Gauge.input p) (T.cache p) = T.rowOK := by
    funext i
    exact congrArg (fun l : List ℕ => decide (T.rows.get [] 15 i.val = l)) (h.features i)
  rw [e]
  exact r.rows j

theorem Pins.fixed (all : ∀ s, hit T.dir s = true) (r : RawFixed T) :
    PayHeader.fixed (Gauge.input p) := by
  refine ⟨fun t => head_of (h.core t) (h.head t) (h.book.q ao (all ao)) (r.header t),
    fun j a b => ?_⟩
  change ((p.move.layout.V j : ℤ) : ℚ) / 2^p.move.layout.e = 0
  rw [h.move.V,r.zeros j a b,Int.cast_zero,zero_div]

theorem Pins.site : BasisHeader.residual (Gauge.input p) (T.cache p) = T.siteOK := by
  funext i
  obtain ⟨d,l,m⟩ := h.move.eq
  have a : BoundaryParts.transferAt (p.policy true) (Unified.transfer p.move)
      (Coefficient.unpack (T.signed i)) i =
      BoundaryParts.transferAt (T.policy true) (Unified.transfer T.move)
        (Coefficient.unpack (T.signed i)) i := by
    rw [h.policyEq,m]
    exact transfer_any ..
  unfold BasisHeader.residual Bank.siteOK
  refine congrArg₂ and a (decide_eq_decide.mpr (forall_congr' fun t => ?_))
  change Coefficient.siteOK (p.policy t) (Coefficient.unpack (T.signed i)) = true ↔ _
  rw [h.policyEq]

theorem Pins.sides (t : Bool) :
    ReadZ.shared (Unified.blocks (Gauge.packet p)) (Unified.reads (Gauge.packet p)) t =
      (T.side t).check (T.basis t) (T.policy t) := by
  rw [← h.policyEq t]
  exact side_eq (h.core t) (h.side t) (h.basis t) (p.policy t)

theorem Pins.copies :
    CopyZ.shared (Unified.blocks (Gauge.packet p)) (Unified.copies (Gauge.packet p)) =
      (CopyZ.ready T.move.layout &&
        decide (∀ j, (T.side false).constants.wc ≤ T.move.layout.cap j)) := by
  obtain ⟨d,l,m⟩ := h.move.eq
  have w := (h.side false).wc
  change (CopyZ.ready p.move.layout &&
    decide (∀ j, (p.layout false).constants.wc ≤ p.move.layout.cap j)) = _
  rw [w,m]

theorem Pins.records (r : ∀ t, decide (T.tiers t = record t (T.core t).r
    (T.side t).constants.u (T.side t).constants.t (T.side t).r (T.policy t)) = true) :
    BatchZ.Checked (Unified.blocks (Gauge.packet p)) T.tiers := by
  intro t
  apply (BatchZ.constsOK_iff _ _ _).mpr
  rw [of_decide_eq_true (r t),← h.policyEq t,← (h.side t).u,← (h.side t).t,← (h.side t).r,
    ← (h.core t).r]
  rfl

theorem Pins.compare {v v' : FreeRound.Vec} {G G' : ℤ} {o o' : Option FreeRound.Vec}
    (a : v = v') (b : G = G') (c : o = o') :
    CopyZ.compareZ (p.policy true) (Unified.transfer p.move) p.move.layout v G o =
      CopyZ.compareZ (T.policy true) (Unified.transfer T.move) T.move.layout v' G' o' := by
  subst a b c
  obtain ⟨d,l,m⟩ := h.move.eq
  rw [h.policyEq,m]
  exact compare_any ..

theorem Pins.fits {v v' : FreeRound.Vec} (a : v = v') :
    CopyZ.fits p.move.layout v = CopyZ.fits T.move.layout v' := by
  subst a
  obtain ⟨d,l,m⟩ := h.move.eq
  rw [m]

theorem Pins.destination : CopyZ.destination (Unified.copies (Gauge.packet p)) = T.destination := by
  funext i
  refine congrArg PayCheck.every (funext fun s => ?_)
  by_cases a : CopyZ.requested T.plan i s
  · obtain ⟨g,o⟩ := h.dest i s a
    exact (ite_eq_left (h.graph.requested.mpr a)).trans
      ((h.compare (funext (h.out i s a)) g o).trans (ite_eq_left a).symm)
  · exact (ite_eq_right fun b => a (h.graph.requested.mp b)).trans (ite_eq_right a).symm

theorem Pins.tag : CopyZ.tag (Unified.copies (Gauge.packet p)) = T.tag := by
  funext l
  by_cases a : CopyZ.marked T.plan l
  · obtain ⟨v,g,o⟩ := h.label l a
    exact (ite_eq_left (h.graph.marked.mpr a)).trans
      ((congrArg₂ and (h.fits (funext v)) (h.compare (funext v) g o)).trans (ite_eq_left a).symm)
  · exact (ite_eq_right fun b => a (h.graph.marked.mp b)).trans (ite_eq_right a).symm

/-- The two graph families in the form of the evidence. -/
theorem Pins.keys (r : ∀ j, j < 128 → shardOK (keyOK T.graph) j = true) :
    Complete (Gauge.input p) Sharded.key 128 := fun j hj => ⟨by
  change shardOK (keyOK p.d) j = true
  rw [h.graph.key]
  exact r j hj⟩

theorem Pins.masks (r : ∀ j, j < 96 → Mask.part T.graph T.plan false j = true) :
    Complete (Gauge.input p) Sharded.mask 96 := fun j hj => ⟨by
  change Mask.part p.d p.p p.strict j = true
  rw [h.strict,h.graph.part]
  exact r j hj⟩

theorem Pins.seed (r : ∀ j, j < 6 →
    window (fun i => PayShard.seedAt T.graph T.plan (PayShard.code i)) j = true) :
    Complete (Gauge.input p) PayShard.starts 6 := fun j hj => ⟨by
  change window (fun i => PayShard.seedAt p.d p.p (PayShard.code i)) j = true
  rw [h.graph.seed]
  exact r j hj⟩

theorem Pins.work (r : RawWork T) (w : ∀ j, j < 384 →
    BatchZ.subwindowK (Unified.blocks (Gauge.packet p)) (Unified.reads (Gauge.packet p))
      T.tiers j = true) : GaugeMask.Work p T.tiers where
  sides t := (h.sides t).trans (r.sides t)
  copy := h.copies.trans r.copy
  batches := ⟨h.records r.records,w⟩
  destinations j hj := by rw [h.destination]; exact r.destinations j hj
  labels j hj := by rw [h.tag]; exact r.labels j hj

/-- The rank premises of `Gauge.windows_bank`, from the separate rank check. -/
theorem Pins.rank (r : T.rankOK = true) (t : Bool) : (p.sheets t).r = ranks t :=
  (h.core t).r.trans (of_decide_eq_true r t)

/-- One set of equations carries every raw check to the packet. The last argument holds the
groups `paid`, `ranges`, `chains` and the row windows in their present form. -/
theorem evidence_of_raw (r : Raw T) (o : Later p T) :
    GaugeMask.Evidence p T.tiers (T.cache p) T.columns T.dir T.cc T.cap T.ns := by
  have all := hits r.path
  refine ⟨h.path r.path,r.pos,h.ready r.ready,o.paid,h.fixed all r.fixed,fun j => ?_,fun t => ?_,
    fun t j => ?_,o.ranges,o.chains,h.seed r.seed,h.keys r.keys,h.masks r.masks,
    h.work r.work o.windows⟩
  · rw [h.site]
    exact r.sites j
  · exact (basis_check (h.basis t) _).trans (r.packed t)
  · change window (ExtraZ.siteOK SiteIndex.numbering p.q (p.sheets t).basis 40) j.val = true
    rw [h.weights all,basis_extra (h.basis t)]
    exact r.extra t j

end Packet

/-- The key and mask groups from the joined scan. The plan is a view of the joint words, so
its link holds by definition and no packet is needed. -/
theorem graph_of_scan (T : Bank) {ps : List KeyPack.Piece} {ys : List ℕ} {N : ℕ}
    (meets : KeyPack.chainJ 0 ps 520198 N = true)
    (keys : ∀ y, y ∈ ps → KeyPack.joinScan T.joint T.lab y.start y.plan = some y.own)
    (sum : N + ys.length = 392348) (up : KeyPack.rising 0 ys = true)
    (extra : ys.all (KeyPack.restOK T.joint T.plan) = true) :
    (∀ j, j < 128 → shardOK (keyOK T.graph) j = true) ∧
      ∀ j, j < 96 → Mask.part T.graph T.plan false j = true := by
  obtain ⟨a,b⟩ := KeyPack.join_checks (KeyPack.linked_plan T.joint T.lab) meets keys sum up extra
  exact ⟨fun j hj => List.all_eq_true.mp a j (List.mem_range.mpr hj),
    fun j hj => List.all_eq_true.mp b j (List.mem_range.mpr hj)⟩

end RawJoin
