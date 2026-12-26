module

public import Growth1324.Lower.Markers.Cells.StateFormulas
public import Growth1324.Lower.Law.Rates
public import Growth1324.Lower.Markers.Cells.SourceCells

/-! # Twelve source cells from state cells at three rational markers

The page sum, the toll and the slice cell are `seenBound`, `tickToll` and `sliceBound`
of `Growth1324.Lower.Markers.Cells.SourceCells`. New here: signed division, all six slots of every
exact state, and the unpromoted endpoint parent, which the library has elsewhere only for interior
sizes. -/
@[expose] public section

/-! ## 1. A missing endpoint equation -/

namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D s : ℝ}

/-- Same limit argument as `end_promoted_parent`, from `Regular.exact_parent`. -/
theorem Turn.end_exact_parent (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (k : Option ℕ) (a c : Forest) :
    stateK k false (node c a) s (T w) =
      ((stateW k false (node c a) s (T w)).scale chosen.x).plus
        ((((stateA k false a s (T w)).cat (lastLocal (lastPrices (uEvent false c)) s (T w))).plus
          (wholeLocal (wholePrices (labelObs k false (node c a))) s (T w))).scale (T w)) := by
  have l : s ∈ Icc 0 w := ⟨hs.1.le,hs.2.le⟩
  have v (p : Weights) := h.left_shapes (hs.2.le.trans h.small) p
  have r := ((h.leftA o l k false a).cat (v (lastPrices (uEvent false c))).2.1).plus
    (v (wholePrices (labelObs k false (node c a)))).2.2
  refine (h.leftK o l k false (node c a)).eq
    (((h.leftW o l k false (node c a)).scale continuousWithinAt_const).plus
      (r.scale h.flat.continuousWithinAt)) ?_
  filter_upwards [h.near,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.2)] with x hx le
  exact h.regular.exact_parent hx.1 hs.1 (show s < x from le).le
    (hs.2.le.trans h.small) hx.2.1 k a c

end
end Domino.Motif.Eight

/-! ## 2. Cells as an arithmetic -/

namespace Domino.Motif.Eight.Arith
open Forest Spatial
noncomputable section

noncomputable instance : Ops ℝ where

structure SCell (q : ℕ) where
  cell : Compact.Cell q

/-- Division by a strictly negative cell flips both signs first. `Bound.div` asks
for a positive lower end, and the red divisor has opposite signs at 19/100 and 7/20. -/
instance (q : ℕ) : Ops (SCell q) where
  add a b := ⟨a.cell+b.cell⟩
  sub a b := ⟨a.cell-b.cell⟩
  mul a b := ⟨a.cell*b.cell⟩
  div a b := if 0 < b.cell.lo then ⟨a.cell/b.cell⟩ else ⟨(-a.cell)/(-b.cell)⟩
  zero := ⟨Compact.Cell.zero⟩
  one := ⟨Compact.Cell.one⟩

abbrev SCell.Safe {q : ℕ} (c : SCell q) : Prop := 0 < c.cell.lo ∨ c.cell.hi < 0
def Holds {q : ℕ} (c : SCell q) (r : ℝ) : Prop := Bound c.cell r

theorem cellSound (q : ℕ) : Sound (Holds (q := q)) SCell.Safe where
  zero := zeroBound
  one := oneBound
  add a b := Bound.add a b
  sub a b := Bound.sub a b
  mul a b := Bound.mul a b
  div {a b x y} s ha hb := by
    change Bound (SCell.cell (if 0 < b.cell.lo then (⟨a.cell/b.cell⟩ : SCell q)
      else ⟨(-a.cell)/(-b.cell)⟩)) (x/y)
    by_cases p : 0 < b.cell.lo
    · rw [ite_eq_left p]
      exact Bound.div ha hb p
    rw [ite_eq_right p,← neg_div_neg_eq]
    have n : 0 < (-b.cell).lo := by
      change 0 < -b.cell.hi
      exact neg_pos.mpr (s.resolve_left p)
    exact (Bound.neg ha).div (Bound.neg hb) n

/-! ## 3. The six slots of the exact real states -/

def vec (A : Six) : Vec ℝ := ⟨A.empty,A.single,A.val,A.l,A.tree,A.ll⟩

theorem vec_plus (A B : Six) : vec (A.plus B) = (vec A).plus (vec B) := rfl
theorem vec_cat (A B : Six) : vec (A.cat B) = (vec A).cat (vec B) := rfl
theorem vec_scale (c : ℝ) (A : Six) : vec (A.scale c) = (vec A).scale c := rfl
theorem vec_restore (t v : ℝ) (A : Six) :
    vec (Eight.restore t v A) = (vec A).restore chosen.y t v := rfl

def coefR : Coef ℝ :=
  ⟨chosen.x,chosen.y,chosen.c,chosen.d,chosen.a,chosen.i,chosen.o,chosen.h,chosen.b,
    chosen.ell,chosen.m⟩

def localR (w : Weights) : Local ℝ := ⟨w.j,w.e,w.h,w.b,w.a,w.i,w.o⟩

def redR (s t : ℝ) : Red ℝ :=
  ⟨chosen.dl s t,chosen.dt s t,chosen.dll s t,chosen.cs s t,redDiv t s⟩

theorem red_formula (s t : ℝ) : redOf coefR s t = redR s t := rfl

theorem vec_reroot (s t b : ℝ) (A : Six) :
    vec (Eight.reroot s t b A) = Arith.reroot chosen.y t (redR s t) b (vec A) := rfl

def shapesR (s t : ℝ) : Shapes ℝ :=
  ⟨vec (pureSix s t),vec (leafSix s t),vec (oneSix s t),vec (twigSix s t),vec (twoSix s t)⟩

theorem shapes_formula (s t : ℝ) :
    shapesOf chosen.y t (pureValue s t) (cutValue s t) = shapesR s t := by
  unfold shapesR twigSix
  rw [scale_eq]
  rfl

theorem vec_last (w : Weights) (s t : ℝ) :
    vec (lastLocal w s t) = lastOf coefR (localR w) (shapesR s t) := rfl

theorem vec_whole (w : Weights) (s t : ℝ) :
    vec (wholeLocal w s t) = wholeOf coefR (localR w) (shapesR s t) := rfl

/-- The site at a slice. The two full vectors are abstract here because the library names them
through the free coordinate only at the actual marker. -/
def sliceSite (s : ℝ) (A Q : Six) : Site ℝ where
  K := coefR
  s := s
  t := Trajectory.actual.point.2.1
  red := redR s Trajectory.actual.point.2.1
  shapes := shapesR s Trajectory.actual.point.2.1
  fullA := vec A
  fullQ := vec Q
  anchor k c u := anchored k c u Trajectory.actual.point.2.1
  lastTest c u := localR (lastPrices (uEvent c u))
  gateTest d := localR (lastPrices (gate d))
  wholeTest k c u := localR (wholePrices (labelObs k c u))
  plain := localR chosen

/-- States of a label at a slice, as a triple. -/
def statesAt (s : ℝ) (u : Forest) (k : Option ℕ) : Trip ℝ :=
  ⟨vec (stateA k false u s Trajectory.actual.point.2.1),
    vec (stateW k false u s Trajectory.actual.point.2.1),
    vec (stateK k false u s Trajectory.actual.point.2.1)⟩

/-- Empty-label premise. At `none`, A is the pure row and W and K are unit rows. The `some d` case is the
endpoint limit of `Regular.initial_parent` with its two companions. -/
def BaseLaw (s : ℝ) (A Q : Six) : Prop :=
  ∀ k, Near k → states (sliceSite s A Q) .nil k = statesAt s .nil k

open Trajectory in
/-- At an interior marker with nonzero red divisor and `BaseLaw`, the recursion is exact for `Near` indices. -/
theorem exact_states {s : ℝ} (hs : s ∈ Set.Ioo 0 actual.marker) (nz : redDiv actual.point.2.1 s ≠ 0)
    {A Q : Six} (base : BaseLaw s A Q) (u : Forest) (k : Option ℕ) (n : Near k) :
    states (sliceSite s A Q) u k = statesAt s u k := by
  induction u generalizing k with
  | nil => exact base k n
  | node c a ic ia =>
    replace ia := ia k n
    replace ic := ic none trivial
    have t := actual.cert.turn
    have o := actual.cert.off
    have w : vec (stateW k false (.node c a) s actual.point.2.1) =
        ((statesAt s a k).A.cat (statesAt s c none).K).scale actual.point.2.1 := by
      have e := t.end_exact_state o hs k a c
      rw [scale_eq] at e
      exact congrArg vec e
    have r := t.end_red o hs k false (.node c a)
    have v : (stateA k false (.node c a) s actual.point.2.1).val =
        (chosen.J s actual.point.2.1 (stateW k false (.node c a) s actual.point.2.1)-
          chosen.cs s actual.point.2.1*anchored k false (.node c a) actual.point.2.1)/
          redDiv actual.point.2.1 s := by
      rw [eq_div_iff nz,mul_comm]
      exact r.value
    have x : vec (stateA k false (.node c a) s actual.point.2.1) =
        Arith.reroot chosen.y actual.point.2.1 (redR s actual.point.2.1)
          (anchored k false (.node c a) actual.point.2.1)
          (vec (stateW k false (.node c a) s actual.point.2.1)) := by
      rw [← vec_reroot,Eight.reroot,← v]
      exact congrArg vec r.restore_eq
    have p : vec (stateK k false (.node c a) s actual.point.2.1) =
        upOf coefR actual.point.2.1 (vec (stateW k false (.node c a) s actual.point.2.1))
          (((vec (stateA k false a s actual.point.2.1)).cat
              (lastOf coefR (localR (lastPrices (uEvent false c)))
                (shapesR s actual.point.2.1))).plus
            (wholeOf coefR (localR (wholePrices (labelObs k false (.node c a))))
              (shapesR s actual.point.2.1))) :=
      congrArg vec (t.end_exact_parent o hs k a c)
    simp only [states,joinStep,ia,ic]
    unfold statesAt
    rw [Trip.mk.injEq]
    refine ⟨?_,?_,?_⟩
    · rw [x,w]
      rfl
    · rw [w]
      rfl
    rw [p,w]
    rfl

/-! ## 4. The four visible slots of one slice -/

open Trajectory (SixCell SixBound sliceCell)
variable {q : ℕ}

def toSix (a : Vec (SCell q)) : SixCell q :=
  ⟨a.empty.cell,a.single.cell,a.val.cell,a.l.cell,a.tree.cell,a.ll.cell⟩
def toSeen (a : Vec (SCell q)) : Fin 4 → Compact.Cell q :=
  ![a.val.cell,a.l.cell,a.tree.cell,a.ll.cell]

theorem VecRel.six {a : Vec (SCell q)} {A : Six} (h : VecRel Holds a (vec A)) :
    SixBound (toSix a) A := ⟨h.empty,h.single,h.val,h.l,h.tree,h.ll⟩

theorem VecRel.seen {a : Vec (SCell q)} {A : Six} (h : VecRel Holds a (vec A)) (i : Fin 4) :
    Bound (toSeen a i) (Eight.seen A i) := by
  fin_cases i
  · exact h.val
  · exact h.l
  · exact h.tree
  exact h.ll

/-- Proposed cells at one marker. `SliceFacts.prom` checks all six slots of `stateK none true` on required split prefixes. -/
structure SliceTable (q : ℕ) where
  site : Site (SCell q)
  prom : Forest → Vec (SCell q)

def SliceTable.src (Z : SliceTable q) (j : ℕ × Forest) : Fin 4 → Compact.Cell q :=
  sliceCell Z.site.t.cell (toSeen (states Z.site j.2 (some j.1)).W)
    (fun x ↦ toSeen (states Z.site x.2 (some j.1)).A) (fun x ↦ toSix (Z.prom x.1)) j.2

end
end Domino.Motif.Eight.Arith

/-! ## 5. All twelve cells -/

namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

variable {m : Menu}

/-- Premises at one slice. Every field is about the same exact size `actual.point.2.1`. -/
structure SliceFacts (m : Menu) (s : ℝ) (Z : SliceTable 20) where
  A : Six
  Q : Six
  inside : s ∈ Set.Ioo 0 actual.marker
  nonzero : redDiv actual.point.2.1 s ≠ 0
  safe : Z.site.red.div.Safe
  /-- Closure of the menu under children, prefixes and suffixes. -/
  N : Finset Forest
  menu : m.labels ⊆ N
  cells : SiteRel (rel := Holds) N Z.site (sliceSite s A Q)
  base : BaseLaw s A Q
  prom : ∀ a ∈ m.labels.erase .nil, ∀ x ∈ (splits a).toFinset,
    VecRel Holds (Z.prom x.1) (vec (stateK none true x.1 s actual.point.2.1))

theorem src_sound {s : ℝ} {Z : SliceTable 20} (h : SliceFacts m s Z) {j : ℕ × Forest}
    (hj : j ∈ seenRows m) (i : Fin 4) :
    Bound (Z.src j i) (seen (sliceB s actual.point.2.1 j.1 j.2) i) := by
  have mem := (mem_product.mp hj).2
  have near : Near (some j.1) := mem_range.mp (mem_product.mp hj).1
  have top : j.2 ∈ h.N := h.menu (mem_erase.mp mem).2
  have st (u : Forest) (hu : u ∈ h.N) :
      TripRel (rel := Holds) (states Z.site u (some j.1)) (statesAt s u (some j.1)) := by
    rw [← exact_states h.inside h.nonzero h.base u _ near]
    exact (cellSound 20).exactRel h.cells h.safe u hu _ near
  exact sliceBound (mem_erase.mp mem).1 h.cells.t (fun i ↦ (st _ top).W.seen i)
    (fun x hx i ↦ (st x.2 (h.cells.needs.parts _ top x (List.mem_toFinset.mp hx)).2).A.seen i)
    (fun x hx ↦ (h.prom j.2 mem x hx).six) i

/-- Toll-weighted total over depths 0 through 4 and nonempty menu labels. -/
def sourceCell (m : Menu) (t : Ticks) (Z : SliceTable 20) (i : Fin 4) : Compact.Cell 20 :=
  seenCell ({()} : Finset Unit) (fun _ ↦ seenRows m) (fun j ↦ (fromTicks t j.1 j.2).toll) Z.src i

variable (P : LawPacket m)

theorem source_sound (g : readyTicks m P.rates.rate = true) {s : ℝ} {Z : SliceTable 20}
    (h : SliceFacts m s Z) :
    SourceCells (q := 8) P.law s (sourceCell m P.rates.rate Z) := by
  intro i
  refine seenBound P.law (onePage (seenRows m)) (fun _ _ j hj ↦ ?_)
    (fun _ _ j hj i ↦ src_sound h hj i) i
  exact tickToll P.law P.binds hj (P.guard g (mem_product.mp hj).1 (mem_product.mp hj).2)

/-- Four coordinates at each of 19/100, 7/20 and 487/1000, all at the one common law. -/
structure TwelveFacts (m : Menu) (low near far : SliceTable 20) where
  low : SliceFacts m (19/100) low
  near : SliceFacts m (7/20) near
  far : SliceFacts m (487/1000) far

theorem twelve (g : readyTicks m P.rates.rate = true) {low near far : SliceTable 20}
    (h : TwelveFacts m low near far) :
    SourceCells (q := 8) P.law (19/100) (sourceCell m P.rates.rate low) ∧
    SourceCells (q := 8) P.law (7/20) (sourceCell m P.rates.rate near) ∧
    SourceCells (q := 8) P.law (487/1000) (sourceCell m P.rates.rate far) :=
  ⟨source_sound P g h.low,source_sound P g h.near,source_sound P g h.far⟩

end
end Domino.Motif.Bind
