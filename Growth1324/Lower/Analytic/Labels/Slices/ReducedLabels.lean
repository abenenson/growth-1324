module

public import Growth1324.Lower.Markers.Cells.MarkerTables

/-! # Undepthed promoted states at a slice

`SliceFacts.prom` asks for cells of `stateK none true` at every slice. Here `promU` supplies them.
The real recursion divides by `siteDiv none`. No sign of that number is assumed or estimated:
the computed cell of the divisor must exclude zero, and the enclosure then gives the real
nonvanishing, for either sign. The blue vector `Q` is fixed to its actual value throughout. -/
@[expose] public section

/-! ## 1. The endpoint equations of one promoted step -/

namespace Domino.Motif.Eight.SliceReal
open Forest Weights Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D s : ℝ}

/-- The red completion at an interior marker, from `end_red`. -/
theorem rerootAt (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Ioo 0 w)
    (nz : redDiv (T w) s ≠ 0) (k : Option ℕ) (c : Bool) (u : Forest) :
    stateA k c u s (T w) =
      Eight.reroot s (T w) (anchored k c u (T w)) (stateW k c u s (T w)) := by
  have r := h.end_red o hs k c u
  unfold redDiv at nz
  rw [Eight.reroot,← r.value,redDiv,mul_div_cancel_left₀ _ nz]
  exact r.restore_eq

/-- Division at an interior marker. Only nonvanishing is used, never a sign. -/
theorem awayAt (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Ioo 0 w)
    (k : Option ℕ) (a c : Forest) (p : (siteBlock k (T w) s).Pivots)
    (nd : siteDiv k (T w) s ≠ 0) :
    stateW k true (node c a) s (T w) = Eight.away (siteBlock k (T w) s) s
      (anchored k true (node c a) (T w)) (sourceVector k a c s (T w)) := by
  have g := h.end_transfer o hs k a c
  have r := h.end_red o hs k true (node c a)
  have e := (siteBlock k (T w) s).residual p r g
  unfold siteDiv at nd
  rw [Eight.away,e,mul_div_cancel_left₀ _ nd]
  exact (siteBlock k (T w) s).recover p r g

/-- Solve, reroot and take the parent, from a source vector `B`. -/
def stepAt (k : Option ℕ) (a c : Forest) (s t : ℝ) (B : Six) : Six :=
  let b := anchored k true (node c a) t
  let W := Eight.away (siteBlock k t s) s b B
  (W.scale chosen.x).plus
    ((((Eight.reroot s t b W).cat (lastSix s t)).plus (knownVector k a c s t)).scale t)

theorem promotedAt (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Ioo 0 w)
    (k : Option ℕ) (a c : Forest) (nz : redDiv (T w) s ≠ 0)
    (p : (siteBlock k (T w) s).Pivots) (nd : siteDiv k (T w) s ≠ 0) :
    stateK k true (node c a) s (T w) =
      stepAt k a c s (T w) (sourceVector k a c s (T w)) := by
  have e := h.end_promoted_parent o hs k a c
  rw [rerootAt h o hs nz k true (node c a),awayAt h o hs k a c p nd] at e
  exact e

end
end Domino.Motif.Eight.SliceReal

/-! ## 2. The generic formulas at real numbers -/

namespace Domino.Motif.Eight.Arith.Promoted
open Forest Weights Spatial
open Trajectory (actual)
noncomputable section

theorem sumVec {ι : Type} [DecidableEq ι] (L : List ι) (n : L.Nodup) (V : ι → Six) :
    vec (sumSix L.toFinset V) = Vec.sum L fun i ↦ vec (V i) := by
  induction L with
  | nil =>
    have e : sumSix (([] : List ι).toFinset) V = zeroSix := by
      unfold sumSix
      rw [List.toFinset_nil,Finset.sum_empty]
      rfl
    rw [e]
    rfl
  | cons i L ih =>
    obtain ⟨no,n⟩ := List.nodup_cons.mp n
    have k : i ∉ L.toFinset := fun x ↦ no (List.mem_toFinset.mp x)
    have e : sumSix (i::L).toFinset V = (V i).plus (sumSix L.toFinset V) := by
      unfold sumSix
      rw [List.toFinset_cons,Finset.sum_insert k]
      rfl
    rw [e,vec_plus,ih n]
    rfl

theorem sumCongr {ι : Type} (L : List ι) {V W : ι → Vec ℝ} (h : ∀ i ∈ L, V i = W i) :
    Vec.sum L V = Vec.sum L W := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have a := h i List.mem_cons_self
    have b := ih fun j hj ↦ h j (List.mem_cons_of_mem i hj)
    change (V i).plus (Vec.sum L V) = (W i).plus (Vec.sum L W)
    rw [a,b]

/-- The list form of the smaller cuts. Erasing one entry is exact because cuts do not repeat. -/
theorem cutsList (k : Option ℕ) (u : Forest) :
    otherCuts k u = (others k u).toFinset ∧ (others k u).Nodup := by
  cases k with
  | none =>
    refine ⟨?_,(split_nodup u).erase _⟩
    ext x
    change x ∈ (splits u).toFinset.erase (u,.nil) ↔ x ∈ ((splits u).erase (u,.nil)).toFinset
    rw [Finset.mem_erase,List.mem_toFinset,List.mem_toFinset,(split_nodup u).mem_erase_iff]
  | some d => exact ⟨rfl,split_nodup u⟩

variable {s : ℝ} {A Q : Six} {k : Option ℕ}

theorem knownAt (st : ∀ u, states (sliceSite s A Q) u k = statesAt s u k) (a c : Forest) :
    known (sliceSite s A Q) k a c = vec (knownVector k a c s actual.point.2.1) := by
  have g : (states (sliceSite s A Q) a k).A = vec (stateA k false a s actual.point.2.1) :=
    congrArg Trip.A (st a)
  have e : (Vec.sum (splits (.node c a)) fun q ↦ (states (sliceSite s A Q) q.2 k).A.cat
      (lastOf (sliceSite s A Q).K ((sliceSite s A Q).lastTest true q.1)
        (sliceSite s A Q).shapes)) =
      vec (sumSix (splits (.node c a)).toFinset (cutVector k s actual.point.2.1)) := by
    refine Eq.trans (sumCongr _ fun q _ ↦ ?_) (sumVec (splits (.node c a)) (split_nodup _)
      (cutVector k s actual.point.2.1)).symm
    exact congrArg (fun v : Trip ℝ ↦ v.A.cat (lastOf coefR
      (localR (lastPrices (uEvent true q.1))) (shapesR s actual.point.2.1))) (st q.2)
  rw [known,g,e]
  rfl

theorem sourceAt (st : ∀ u, states (sliceSite s A Q) u k = statesAt s u k) (a c : Forest)
    {get : Forest → Vec ℝ}
    (hg : ∀ q ∈ others k (.node c a), get q.1 = vec (stateK none true q.1 s actual.point.2.1)) :
    source (sliceSite s A Q) k a c get = vec (sourceVector k a c s actual.point.2.1) := by
  obtain ⟨e,n⟩ := cutsList k (.node c a)
  have w : (states (sliceSite s A Q) (.node c a) k).W =
      vec (stateW k false (.node c a) s actual.point.2.1) := congrArg Trip.W (st _)
  have m : (Vec.sum (others k (.node c a)) fun q ↦
      (states (sliceSite s A Q) q.2 k).A.cat (get q.1)) =
      vec (sumSix (otherCuts k (.node c a)) (inside k s actual.point.2.1)) := by
    rw [e]
    refine Eq.trans (sumCongr _ fun q hq ↦ ?_) (sumVec (others k (.node c a)) n
      (inside k s actual.point.2.1)).symm
    rw [st q.2,hg q hq]
    rfl
  rw [source,w,m,knownAt st a c]
  cases k <;> rfl

/-- The library's block, with its six-vectors read as generic vectors. -/
def blockVec (m : Eight.Block) : Block ℝ := ⟨m.t,vec m.Q,vec m.R,vec m.Z⟩

theorem solveVec (m : Eight.Block) (B : Six) (v : ℝ) :
    (blockVec m).solve coefR (vec B) v = vec (m.solve B v) := rfl

theorem divisorVec (m : Eight.Block) (s : ℝ) :
    (blockVec m).divisor coefR (redR s m.t) = m.divisor s := rfl

theorem awayVec (m : Eight.Block) (s b : ℝ) (B : Six) :
    (blockVec m).away coefR (redR s m.t) b (vec B) = vec (Eight.away m s b B) := rfl

/-- The slice site with the actual blue vector. Later `promotedSlice` requires `BaseLaw` for `A`. -/
abbrev blueSite (s : ℝ) (A : Six) : Site ℝ :=
  sliceSite s A (six blueCount chosen.blue s actual.point.2.1)

/-- With the actual blue vector, the slice block agrees with the real block at every depth. -/
theorem blockAt (s : ℝ) (A : Six) (k : Option ℕ) :
    blockOf (blueSite s A) k = blockVec (siteBlock k actual.point.2.1 s) := by
  cases k <;> rfl

theorem coreAt (s : ℝ) (A : Six) (k : Option ℕ) (a c : Forest) (B : Six) :
    core (blueSite s A) k (anchored k true (.node c a) actual.point.2.1) (vec B)
        (vec (knownVector k a c s actual.point.2.1)) =
      vec (SliceReal.stepAt k a c s actual.point.2.1 B) := by
  let b := anchored k true (.node c a) actual.point.2.1
  have e : (blockOf (blueSite s A) k).away (blueSite s A).K (blueSite s A).red b (vec B) =
      vec (Eight.away (siteBlock k actual.point.2.1 s) s b B) := by
    rw [blockAt]
    exact awayVec (siteBlock k actual.point.2.1 s) s b B
  refine Eq.trans (congrArg (fun W : Vec ℝ ↦ upOf (blueSite s A).K (blueSite s A).t W
    (((reroot (blueSite s A).K.y (blueSite s A).t (blueSite s A).red b W).cat
      (lastOf (blueSite s A).K (blueSite s A).plain (blueSite s A).shapes)).plus
        (vec (knownVector k a c s actual.point.2.1)))) e) ?_
  rfl

/-! ## 3. The recursion is exact at a slice -/

/-- `promU` at a slice is the endpoint state, once `n` counts every vertex of the label. The
two divisors enter only through nonvanishing. -/
theorem promotedSlice {s : ℝ} {A : Six} (hs : s ∈ Set.Ioo 0 actual.marker)
    (nz : redDiv actual.point.2.1 s ≠ 0)
    (piv : (siteBlock none actual.point.2.1 s).Pivots)
    (nd : siteDiv none actual.point.2.1 s ≠ 0)
    (base : BaseLaw s A (six blueCount chosen.blue s actual.point.2.1))
    (n : ℕ) (u : Forest) (hu : Checker.Direct.Cuts.nodes u ≤ n) :
    promU (blueSite s A) n u = vec (stateK none true u s actual.point.2.1) := by
  have st (v : Forest) : states (blueSite s A) v none = statesAt s v none :=
    exact_states hs nz base v none trivial
  induction n generalizing u with
  | zero =>
    cases u with
    | nil =>
      rw [empty_promoted]
      rfl
    | node c a => simp [Checker.Direct.Cuts.nodes] at hu
  | succ n ih =>
    cases u with
    | nil =>
      rw [empty_promoted]
      rfl
    | node c a =>
      have g : source (blueSite s A) none a c (promU (blueSite s A) n) =
          vec (sourceVector none a c s actual.point.2.1) := by
        refine sourceAt st a c fun q hq ↦ ih q.1 ?_
        have m : (q.1,q.2) ∈ otherCuts none (.node c a) := by
          rw [(cutsList none (.node c a)).1]
          exact List.mem_toFinset.mpr hq
        have l := other_smaller m
        omega
      have r : stateK none true (.node c a) s actual.point.2.1 =
          SliceReal.stepAt none a c s actual.point.2.1
            (sourceVector none a c s actual.point.2.1) :=
        SliceReal.promotedAt actual.cert.turn actual.cert.off hs none a c nz piv nd
      have e : promU (blueSite s A) (n+1) (.node c a) =
          core (blueSite s A) none ((blueSite s A).anchor none true (.node c a))
            (source (blueSite s A) none a c (promU (blueSite s A) n))
            (known (blueSite s A) none a c) := by
        rw [promU]
      rw [e,g,knownAt st a c]
      exact (coreAt s A none a c _).trans (congrArg vec r.symm)

/-! ## 4. The signed guard, proved -/

variable {q : ℕ}

theorem guard_pos {c : SCell q} {r : ℝ} (h : Holds c r) (a : 0 < c.cell.lo) : 0 < r := by
  have b : Bound c.cell r := h
  exact b.mem.pos a

theorem guard_neg {c : SCell q} {r : ℝ} (h : Holds c r) (a : c.cell.hi < 0) : r < 0 := by
  have b : Bound c.cell r := h
  have n : 0 < (-c.cell).lo := by
    change 0 < -c.cell.hi
    exact neg_pos.mpr a
  exact neg_pos.mp (b.mem.neg.pos n)

/-- Either sign of the cell gives nonvanishing. The flag of a cell that touches zero is false. -/
theorem guard_ne {c : SCell q} {r : ℝ} (s : c.Safe) (h : Holds c r) : r ≠ 0 :=
  Or.elim s (fun a ↦ (guard_pos h a).ne') (fun a ↦ (guard_neg h a).ne)

section Relations
variable {α ρ : Type} [Ops α] [Ops ρ] {rel : α → ρ → Prop} {safe : α → Prop}
  (H : Sound rel safe) {q : Coef α} {Q : Coef ρ} (hq : CoefRel (rel := rel) q Q)
  {m : Block α} {M : Block ρ} (hm : BlockRel (rel := rel) m M)
include H hq hm

theorem denRel {r : α} {R : ρ} (a : rel r R) : rel (m.den q r) (M.den Q R) :=
  H.sub (H.sub H.one hm.Q.empty) (H.mul a (H.add hq.x hm.Z.empty))

theorem valRel : rel (m.valDen q) (M.valDen Q) := H.sub H.one (H.mul hm.R.val hq.x)

/-- The three pivots suffice here. The determinant guard is not an input. -/
theorem solveRel (go : safe (m.den q m.R.empty)) (gv : safe (m.valDen q))
    (gi : safe (m.den q m.R.val)) {f : Vec α} {F : Vec ρ} {a : α} {A : ρ}
    (hf : VecRel rel f F) (ha : rel a A) : VecRel rel (m.solve q f a) (M.solve Q F A) := by
  have e : rel (m.e q f) (M.e Q F) := H.div go hf.empty (denRel H hq hm hm.R.empty)
  have ke : rel (m.ke q f) (M.ke Q F) := H.mul (H.add hq.x hm.Z.empty) e
  have te := H.mul hm.t e
  have j : rel (m.j q f) (M.j Q F) :=
    H.div go (H.add (H.add (H.add (H.add hf.single (H.mul te hm.Q.empty))
      (H.mul e hm.Q.single)) (H.mul hm.R.empty (H.add (H.mul e hm.Z.single)
        (H.mul te hm.Z.empty)))) (H.mul hm.R.single ke)) (denRel H hq hm hm.R.empty)
  have kj : rel (m.kj q f) (M.kj Q F) :=
    H.add (H.add (H.mul hq.x j) (H.mul e hm.Z.single)) (H.mul (H.add j te) hm.Z.empty)
  have me : rel (m.mix Vec.empty) (M.mix Vec.empty) :=
    H.add hm.Q.empty (H.mul hm.R.val hm.Z.empty)
  have v : rel (m.v q f a) (M.v Q F A) :=
    H.div gv (H.add hf.val (H.mul ha (H.add hm.Q.val (H.mul hm.R.val hm.Z.val))))
      (valRel H hq hm)
  have l : rel (m.l q f a) (M.l Q F A) :=
    H.div gi (H.add (H.add (H.add hf.l (H.mul hm.R.l ke)) (H.mul (H.mul hm.t ha) me))
      (H.mul ha (H.add hm.Q.l (H.mul hm.R.val hm.Z.l)))) (denRel H hq hm hm.R.val)
  have n := H.add l (H.mul hm.t ha)
  have tr : rel (m.tr q f a) (M.tr Q F A) :=
    H.div gi (H.add (H.add (H.add hf.tree (H.mul hm.R.tree ke))
      (H.mul (H.mul (H.mul hm.t hq.y) n) me))
      (H.mul ha (H.add hm.Q.tree (H.mul hm.R.val hm.Z.tree)))) (denRel H hq hm hm.R.val)
  have two : rel (m.two q f a) (M.two Q F A) :=
    H.div gi (H.add (H.add (H.add (H.add (H.add hf.ll (H.mul hm.R.ll ke))
      (H.mul hm.R.l kj)) (H.mul (H.mul hm.t n) me))
      (H.mul n (H.add hm.Q.single (H.mul hm.R.val hm.Z.single))))
      (H.mul ha (H.add hm.Q.ll (H.mul hm.R.val hm.Z.ll)))) (denRel H hq hm hm.R.val)
  exact ⟨e,j,v,l,tr,two⟩

/-- The computed determinant encloses the exact one before its own guard is tested. -/
theorem divisorRel {k : Red α} {K : Red ρ} (hk : RedRel (rel := rel) k K)
    (go : safe (m.den q m.R.empty)) (gv : safe (m.valDen q)) (gi : safe (m.den q m.R.val)) :
    rel (m.divisor q k) (M.divisor Q K) :=
  H.sub hk.div (H.jRel hk (solveRel H hq hm go gv gi H.vzero H.one))
end Relations

variable {s : ℝ} {A : Six} {N : Finset Forest} {z : Site (SCell q)}
  (h : SiteRel (rel := Holds) N z (blueSite s A))
  (g : (blockOf z none).Safe z.K SCell.Safe z.red)
include h g

/-- The integer cell of the undepthed divisor contains the real `siteDiv none`. Its sign at
`7/20`, or at any other slice, is read from this cell and from nothing else. -/
theorem detCell :
    Holds ((blockOf z none).divisor z.K z.red) (siteDiv none actual.point.2.1 s) := by
  have b := (cellSound q).blockRel h none
  rw [blockAt] at b
  have d := divisorRel (cellSound q) h.K b h.red g.outer g.value g.inner
  have e : (blockVec (siteBlock none actual.point.2.1 s)).divisor (blueSite s A).K
      (blueSite s A).red = siteDiv none actual.point.2.1 s := divisorVec _ s
  exact Eq.subst (motive := Holds ((blockOf z none).divisor z.K z.red)) e d

/-- All four nonvanishing facts of the undepthed block follow from the four signed guards. -/
theorem blockGuard :
    (siteBlock none actual.point.2.1 s).Pivots ∧ siteDiv none actual.point.2.1 s ≠ 0 := by
  have b := (cellSound q).blockRel h none
  rw [blockAt] at b
  have o := guard_ne g.outer (denRel (cellSound q) h.K b b.R.empty)
  have v := guard_ne g.value (valRel (cellSound q) h.K b)
  have i := guard_ne g.inner (denRel (cellSound q) h.K b b.R.val)
  exact ⟨⟨o,v,i⟩,guard_ne g.det (detCell h g)⟩

/-- The sign is a conclusion. Exactly one branch can hold for a given cell. -/
theorem detSign :
    (0 < ((blockOf z none).divisor z.K z.red).cell.lo ∧ 0 < siteDiv none actual.point.2.1 s) ∨
    (((blockOf z none).divisor z.K z.red).cell.hi < 0 ∧
      siteDiv none actual.point.2.1 s < 0) :=
  Or.elim g.det (fun a ↦ .inl ⟨a,guard_pos (detCell h g) a⟩)
    (fun a ↦ .inr ⟨a,guard_neg (detCell h g) a⟩)

/-- Cells of every undepthed promoted state on the finite set. -/
theorem promCell (hs : s ∈ Set.Ioo 0 actual.marker) (red : z.red.div.Safe)
    (base : BaseLaw s A (six blueCount chosen.blue s actual.point.2.1))
    {u : Forest} (hu : u ∈ N) :
    VecRel Holds (promU z (Checker.Direct.Cuts.nodes u) u)
      (vec (stateK none true u s actual.point.2.1)) := by
  obtain ⟨p,d⟩ := blockGuard h g
  have nz : redDiv actual.point.2.1 s ≠ 0 := guard_ne red h.red.div
  rw [← promotedSlice hs nz p d base (Checker.Direct.Cuts.nodes u) u le_rfl]
  exact (cellSound q).promRel h red g _ u hu

end
end Domino.Motif.Eight.Arith.Promoted

/-! ## 5. The three slices -/

namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

variable {m : Menu} {s : ℝ} {z : Site (SCell 20)}

/-- Premises at one slice after the promoted cells are computed. Against `SliceFacts`, the
fields `prom` and `nonzero` are gone, `Q` is fixed, and the only new field is `common`: four
integer tests on computed cells. -/
structure SliceInputs (m : Menu) (s : ℝ) (z : Site (SCell 20)) where
  A : Six
  inside : s ∈ Set.Ioo 0 actual.marker
  red : z.red.div.Safe
  common : (blockOf z none).Safe z.K SCell.Safe z.red
  N : Finset Forest
  menu : m.labels ⊆ N
  cells : SiteRel (rel := Holds) N z (Arith.Promoted.blueSite s A)
  base : BaseLaw s A (Eight.six blueCount chosen.blue s actual.point.2.1)

/-- The table whose promoted cells are the evaluator's own output. -/
abbrev tableOf (z : Site (SCell 20)) : SliceTable 20 where
  site := z
  prom u := promU z (Checker.Direct.Cuts.nodes u) u

def SliceInputs.facts (h : SliceInputs m s z) : SliceFacts m s (tableOf z) where
  A := h.A
  Q := Eight.six blueCount chosen.blue s actual.point.2.1
  inside := h.inside
  nonzero := Arith.Promoted.guard_ne h.red h.cells.red.div
  safe := h.red
  N := h.N
  menu := h.menu
  cells := h.cells
  base := h.base
  prom a ha x hx := Arith.Promoted.promCell h.cells h.common h.inside h.red h.base
    (h.cells.needs.parts a (h.menu (mem_erase.mp ha).2) x (List.mem_toFinset.mp hx)).1

/-- The three interiority premises hold at the actual turn. -/
theorem slices_inside : (19/100 : ℝ) ∈ Set.Ioo 0 actual.marker ∧
    (7/20 : ℝ) ∈ Set.Ioo 0 actual.marker ∧ (487/1000 : ℝ) ∈ Set.Ioo 0 actual.marker :=
  ⟨actual.cert.left_mem,actual.cert.right_inside actual.cert.near_mem,
    actual.cert.right_inside actual.cert.far_mem⟩

/-- Three slices with three site tables. Each carries its own four guards. -/
def twelveInputs {low near far : Site (SCell 20)} (a : SliceInputs m (19/100) low)
    (b : SliceInputs m (7/20) near) (c : SliceInputs m (487/1000) far) :
    TwelveFacts m (tableOf low) (tableOf near) (tableOf far) :=
  ⟨a.facts,b.facts,c.facts⟩

/-- At `19/100` the undepthed divisor is negative without any cell. -/
theorem left_undepthed : siteDiv none actual.point.2.1 (19/100) ≤ -actual.point.2.1 :=
  actual.cert.turn.below_red actual.cert.off actual.cert.left_mem actual.cert.left_pin.le none

end
end Domino.Motif.Bind
