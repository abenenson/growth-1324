module

public import Growth1324.Lower.Analytic.Labels.Values.StoredValues
public import Growth1324.Lower.Analytic.Labels.Slices.EmptyLabel
public import Growth1324.Lower.Analytic.Labels.Slices.ClosedLabels

/-! # Site tables of the three slices, from the determinant certificates

A certificate of `Growth1324.Lower.Analytic.Labels.Values.ValueTests`
already encloses the red functional, the shapes, the value and the full blue vector at its marker.
`Cert.site` rounds these cells outward to 20 digits and adds the finite price tests. `Cert.siteRel`
proves `SiteRel` given the checks and hypotheses below. For `threeInputs` only `AnchorCells` remains. It omits the marker, so
one table of anchors serves all three slices. No anchor cell is supplied here. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Det
open Forest Weights Set Spatial SharedRed
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Outward rounding, without a second table -/

/-- Floor of the lower end and ceiling of the upper end. -/
def roundCell (a : Compact.Cell 31) : Compact.Cell 20 := ⟨a.lo/10^11,-((-a.hi)/10^11),a.ok⟩
def down (a : Num) : SCell 20 := ⟨roundCell a.cell⟩

theorem down_sound {a : Num} {r : ℝ} (h : Holds a r) : Holds (down a) r := by
  have g : Bound a.cell r := h
  have p : (10^11 : ℤ) ≠ 0 := by norm_num
  have l : a.cell.lo/10^11*10^11 ≤ a.cell.lo := Int.ediv_mul_le _ p
  have v : (-a.cell.hi)/10^11*10^11 ≤ -a.cell.hi := Int.ediv_mul_le _ p
  have u : a.cell.hi ≤ -((-a.cell.hi)/10^11)*10^11 := by
    rw [neg_mul]
    exact le_neg.mpr v
  have n : nest20 a.cell (roundCell a.cell) = true :=
    Bool.and_eq_true_iff.mpr ⟨g.ok,Bool.and_eq_true_iff.mpr ⟨g.ok,decide_eq_true ⟨l,u⟩⟩⟩
  exact nest20_sound g n

def downVec (a : Vec Num) : Vec (SCell 20) :=
  ⟨down a.empty,down a.single,down a.val,down a.l,down a.tree,down a.ll⟩
def downRed (a : Red Num) : Red (SCell 20) :=
  ⟨down a.dl,down a.dt,down a.dll,down a.cs,down a.div⟩
def downCoef (a : Coef Num) : Coef (SCell 20) :=
  ⟨down a.x,down a.y,down a.c,down a.d,down a.a,down a.i,down a.o,down a.h,down a.b,
    down a.ell,down a.m⟩
def downLocal (a : Local Num) : Local (SCell 20) :=
  ⟨down a.j,down a.e,down a.h,down a.b,down a.a,down a.i,down a.o⟩
def downShapes (a : Shapes Num) : Shapes (SCell 20) :=
  ⟨downVec a.pure,downVec a.leaf,downVec a.one,downVec a.twig,downVec a.two⟩

theorem downVec_sound {a : Vec Num} {A : Vec ℝ} (h : VecRel Holds a A) :
    VecRel Holds (downVec a) A :=
  ⟨down_sound h.empty,down_sound h.single,down_sound h.val,down_sound h.l,down_sound h.tree,
    down_sound h.ll⟩

theorem downRed_sound {a : Red Num} {A : Red ℝ} (h : RedRel (rel := Holds) a A) :
    RedRel (rel := Holds) (downRed a) A :=
  ⟨down_sound h.dl,down_sound h.dt,down_sound h.dll,down_sound h.cs,down_sound h.div⟩

theorem downCoef_sound {a : Coef Num} {A : Coef ℝ} (h : CoefRel (rel := Holds) a A) :
    CoefRel (rel := Holds) (downCoef a) A :=
  ⟨down_sound h.x,down_sound h.y,down_sound h.c,down_sound h.d,down_sound h.a,down_sound h.i,
    down_sound h.o,down_sound h.h,down_sound h.b,down_sound h.ell,down_sound h.m⟩

theorem downLocal_sound {a : Local Num} {A : Local ℝ} (h : LocalRel (rel := Holds) a A) :
    LocalRel (rel := Holds) (downLocal a) A :=
  ⟨down_sound h.j,down_sound h.e,down_sound h.h,down_sound h.b,down_sound h.a,down_sound h.i,
    down_sound h.o⟩

theorem downShapes_sound {a : Shapes Num} {A : Shapes ℝ} (h : ShapesRel (rel := Holds) a A) :
    ShapesRel (rel := Holds) (downShapes a) A :=
  ⟨downVec_sound h.pure,downVec_sound h.leaf,downVec_sound h.one,downVec_sound h.twig,
    downVec_sound h.two⟩

/-! ## 2. The price tests are finite

`lastPrices` reads a test at the empty list, the leaf, the path and the pair, and `wholePrices` reads it
at the last three. All these values are natural numbers with a closed form. -/

structure Four where
  none : ℕ
  one : ℕ
  path : ℕ
  pair : ℕ
  deriving DecidableEq

structure Reads (n : Four) (G : Obs) : Prop where
  none : G .nil = n.none
  one : G leaf = n.one
  path : G twig = n.path
  pair : G two = n.pair

def tally (u v : Forest) : ℕ := if u = v then 1 else 0

theorem tally_cast (u v : Forest) : ((tally u v : ℕ) : ℝ) = if u = v then 1 else 0 := by
  by_cases h : u = v <;> simp [tally,h]

theorem cast_if (p : Prop) [Decidable p] (n : ℕ) :
    ((if p then n else 0 : ℕ) : ℝ) = if p then (n : ℝ) else 0 := by
  by_cases h : p <;> simp [h]

theorem censored_nil (u : Forest) : Rates.censored u .nil = 0 := by
  simp [Rates.censored.eq_1 u .nil]

theorem censored_node (u c f : Forest) : Rates.censored u (.node c f) =
    (if u = .node c f then 1 else 0)+Rates.censored u (c.join f) := by
  rw [Rates.censored.eq_1 u (.node c f),dite_eq_right (by simp),promote]

theorem censored_leaf (u : Forest) : Rates.censored u leaf = (tally u leaf : ℝ) := by
  have e : Rates.censored u leaf = (if u = leaf then 1 else 0)+Rates.censored u .nil :=
    censored_node u .nil .nil
  rw [e,censored_nil,add_zero,tally_cast]

theorem censored_twig (u : Forest) :
    Rates.censored u twig = ((tally u twig+tally u leaf : ℕ) : ℝ) := by
  have e : Rates.censored u twig = (if u = twig then 1 else 0)+Rates.censored u leaf :=
    censored_node u leaf .nil
  rw [e,censored_leaf,Nat.cast_add,tally_cast u twig]

theorem censored_two (u : Forest) :
    Rates.censored u two = ((tally u two+tally u leaf : ℕ) : ℝ) := by
  have e : Rates.censored u two = (if u = two then 1 else 0)+Rates.censored u leaf :=
    censored_node u .nil leaf
  rw [e,censored_leaf,Nat.cast_add,tally_cast u two]

theorem u_exact (u f : Forest) : uEvent false u f = if u = f.mirror then 1 else 0 := by
  simp only [uEvent,Bool.false_eq_true,ite_false,Rates.exactMark]

theorem u_censored (u f : Forest) : uEvent true u f = Rates.censored u f.mirror := by
  simp only [uEvent,ite_true]

/-- Values of `uEvent`. The leaf, the path and the pair are their own mirrors. -/
def uFour (c : Bool) (u : Forest) : Four :=
  match c with
  | false => ⟨tally u .nil,tally u leaf,tally u twig,tally u two⟩
  | true => ⟨0,tally u leaf,tally u twig+tally u leaf,tally u two+tally u leaf⟩

theorem u_reads (c : Bool) (u : Forest) : Reads (uFour c u) (uEvent c u) := by
  cases c with
  | false =>
    exact ⟨(u_exact u .nil).trans (tally_cast u .nil).symm,
      (u_exact u leaf).trans (tally_cast u leaf).symm,
      (u_exact u twig).trans (tally_cast u twig).symm,
      (u_exact u two).trans (tally_cast u two).symm⟩
  | true =>
    exact ⟨(u_censored u .nil).trans ((censored_nil u).trans Nat.cast_zero.symm),
      (u_censored u leaf).trans (censored_leaf u),
      (u_censored u twig).trans (censored_twig u),
      (u_censored u two).trans (censored_two u)⟩

/-- Values of `vEvent`. A root is counted when its child list is deep enough. -/
def vFour (c : Bool) (u : Forest) (d : ℕ) : Four :=
  ⟨0,if d ≤ 0 then (uFour c u).none else 0,if d ≤ 1 then (uFour c u).none else 0,
    if d ≤ 0 then (uFour c u).one+(uFour c u).none else 0⟩

theorem v_leaf (c : Bool) (u : Forest) (d : ℕ) :
    vEvent c u d leaf = if d ≤ 0 then ((uFour c u).none : ℝ) else 0 := by
  have e : vEvent c u d leaf = (if d ≤ 0 then uEvent c u .nil else 0)+0 := rfl
  rw [e,(u_reads c u).none,add_zero]

theorem v_reads (c : Bool) (u : Forest) (d : ℕ) : Reads (vFour c u d) (vEvent c u d) := by
  refine ⟨Nat.cast_zero.symm,?_,?_,?_⟩
  · exact (v_leaf c u d).trans (cast_if (d ≤ 0) (uFour c u).none).symm
  · have e : vEvent c u d twig = (if d ≤ 1 then uEvent c u .nil else 0)+0 := rfl
    rw [e,(u_reads c u).none,add_zero]
    exact (cast_if (d ≤ 1) (uFour c u).none).symm
  have e : vEvent c u d two = (if d ≤ 0 then uEvent c u leaf else 0)+vEvent c u d leaf := rfl
  rw [e,v_leaf,(u_reads c u).one]
  refine Eq.trans ?_ (cast_if (d ≤ 0) ((uFour c u).one+(uFour c u).none)).symm
  by_cases h : d ≤ 0
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,Nat.cast_add]
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,add_zero]

def labelFour (k : Option ℕ) (c : Bool) (u : Forest) : Four :=
  match k with
  | none => uFour c u
  | some d => vFour c u d

theorem label_reads (k : Option ℕ) (c : Bool) (u : Forest) :
    Reads (labelFour k c u) (labelObs k c u) := by
  cases k with
  | none => exact u_reads c u
  | some d => exact v_reads c u d

/-- The last depths of the empty list, the leaf, the path and the pair are 0, 1, 2 and 1. -/
def gateFour (d : ℕ) : Four :=
  ⟨if d ≤ 0 then 1 else 0,if d ≤ 1 then 1 else 0,if d ≤ 2 then 1 else 0,if d ≤ 1 then 1 else 0⟩

theorem gate_reads (d : ℕ) : Reads (gateFour d) (gate d) := by
  have g (n : ℕ) : (if d ≤ n then (1:ℝ) else 0) = ((if d ≤ n then 1 else 0 : ℕ) : ℝ) := by
    rw [cast_if,Nat.cast_one]
  exact ⟨g 0,g 1,g 2,g 1⟩

/-! ## 3. Price cells -/

def natCell (n : ℕ) : Num := pt ((n : ℤ)*S31)

theorem nat_sound (n : ℕ) : Holds (natCell n) (n : ℝ) := by
  have h := pt_sound ((n : ℤ)*S31)
  have e : at31 ((n : ℤ)*S31) = (n : ℝ) := by
    unfold at31
    rw [Int.cast_mul,Int.cast_natCast]
    exact mul_div_cancel_right₀ _ (Compact.Cell.pos 31).ne'
  rw [e] at h
  exact h

def lastCells (n : Four) : Local Num :=
  ⟨plainC.j*natCell n.none,plainC.e*natCell n.one,plainC.h*natCell n.path,plainC.b*natCell n.pair,
    plainC.a,plainC.i,plainC.o⟩
def wholeCells (n : Four) : Local Num :=
  ⟨plainC.j,plainC.e,plainC.h,plainC.b,
    plainC.a*natCell n.one,plainC.i*natCell n.path,plainC.o*natCell n.pair⟩

theorem nat_reads {n : ℕ} {x : ℝ} (e : x = n) : Holds (natCell n) x := by
  rw [e]
  exact nat_sound n

theorem last_sound {n : Four} {G : Obs} (r : Reads n G) :
    LocalRel (rel := Holds) (lastCells n) (localR (lastPrices G)) := by
  have H := cellSound 31
  have p := plain_sound
  exact ⟨H.mul p.j (nat_reads r.none),H.mul p.e (nat_reads r.one),H.mul p.h (nat_reads r.path),
    H.mul p.b (nat_reads r.pair),p.a,p.i,p.o⟩

theorem whole_sound {n : Four} {G : Obs} (r : Reads n G) :
    LocalRel (rel := Holds) (wholeCells n) (localR (wholePrices G)) := by
  have H := cellSound 31
  have p := plain_sound
  exact ⟨p.j,p.e,p.h,p.b,H.mul p.a (nat_reads r.one),H.mul p.i (nat_reads r.path),
    H.mul p.o (nat_reads r.pair)⟩

/-! ## 4. The full vectors and the determinant share one source -/

/-- The undepthed divisor is a function of the blue vector `blueAt s`, the size and the marker. -/
theorem det_of_blue (s : ℝ) : siteDiv none actual.point.2.1 s =
    (undepthedOf actual.point.2.1 (vec (blueAt s)) (vec (pureSix s actual.point.2.1))
      (vec (lastSix s actual.point.2.1))).divisor coefR (redR s actual.point.2.1) := rfl

theorem fullA_real (s t y : ℝ) :
    (completeOf coefR t (Eight.u t) y (vec (lastSix s t)) (vec (wholeSix s t))).restore
      coefR.y t y = vec (fullA (s,t,y)) := rfl

/-- The vector `A` needs no literal: it is the restored elimination at the value bracket. -/
def Cert.wideA (d : Cert) : Vec Num :=
  (completeOf coefC timeC redsC.u d.hull d.tab.last d.tab.whole).restore coefC.y timeC d.hull

/-- What `Cert.det_sound` proves and then drops: `Q` encloses the actual blue vector. The same
premises enclose the actual full vector. -/
theorem Cert.vectors {d : Cert} (bot : 1 ≤ baseValue actual.point.2.1) (g : d.Good)
    {Q : Vec Num} {D : Num} (ok : d.detCheck Q D = true) :
    VecRel Holds Q (vec (blueAt d.real)) ∧ VecRel Holds d.wideA (vec (fullAt d.real)) := by
  simp only [Cert.detCheck,Bool.and_eq_true] at ok
  obtain ⟨gs,cq,_⟩ := ok
  have H := cellSound 31
  have S := Table.solves_sound gs
  have y := Cert.hull_sound g
  have F := vecWithin_sound (fullRel H coef_sound time_sound reds_sound.u y
    g.facts.last g.facts.whole S) cq
  have C := completeRel H coef_sound time_sound reds_sound.u y g.facts.last g.facts.whole S
  have A := H.vrestore coef_sound.y time_sound y C
  have v := actual.cert.turn.value_strip (Ioo_subset_Icc_self g.inside)
  have hx : ((d.real,actual.point.2.1,markerValue actual.point.2.1 d.real) : Point) ∈
      Station.rect := ⟨⟨g.inside.1.le,time_domain.1,bot.trans v.1⟩,
        ⟨(g.inside.2.trans marker_half).le,time_domain.2,v.2.trans value_top⟩⟩
  have safe := Station.safe_rect.safe hx
  have q : blueAt d.real = fullQ (d.real,actual.point.2.1,markerValue actual.point.2.1 d.real) :=
    actual.cert.turn.marker_Q actual.cert.off g.inside safe
  have a : fullAt d.real = fullA (d.real,actual.point.2.1,markerValue actual.point.2.1 d.real) :=
    actual.cert.turn.marker_A actual.cert.off g.inside safe
  rw [q,a]
  exact ⟨F,A⟩

/-- The same certificate gives both ends of the link: the vector and the divisor computed from it. -/
theorem Cert.link {d : Cert} (bot : 1 ≤ baseValue actual.point.2.1) (g : d.Good)
    {Q : Vec Num} {D : Num} (ok : d.detCheck Q D = true) :
    VecRel Holds Q (vec (blueAt d.real)) ∧ Bound D.cell
      ((undepthedOf actual.point.2.1 (vec (blueAt d.real)) (vec (pureSix d.real actual.point.2.1))
        (vec (lastSix d.real actual.point.2.1))).divisor coefR (redR d.real actual.point.2.1)) :=
  ⟨(Cert.vectors bot g ok).1,Cert.det_sound bot g ok⟩

/-- Second half of `Table.sound`, which proves the shapes and does not export them. -/
theorem Table.shapes_sound {t : Table} {a : Num} {s : ℝ} (hs : Holds a s) (small : s ≤ 1)
    (ok : t.check a = true) :
    ShapesRel (rel := Holds) (rawShapes a) (shapesR s actual.point.2.1) := by
  simp only [Table.check,Bool.and_eq_true] at ok
  obtain ⟨_,_,gg,_⟩ := ok
  have H := cellSound 31
  have p : Holds (pureOf redsC a) (pureValue s actual.point.2.1) :=
    pureRel H reds_sound hs (safeB_iff.mp gg)
  have q : Holds (cutOf redsC a timeC) (cutValue s actual.point.2.1) := by
    rw [← cut_real time_domain small]
    exact cutRel H reds_sound hs time_sound (safeB_iff.mp gg)
  rw [← shapes_formula]
  exact H.shapesRel coef_sound.y time_sound p q

/-! ## 5. The site -/

/-- All data of a slice except the anchors. The anchor slot holds a dummy that nothing below uses. -/
def Cert.bare (d : Cert) (Q : Vec Num) : Site (SCell 20) where
  K := downCoef coefC
  s := down (mark d.k)
  t := down timeC
  red := downRed d.tab.red
  shapes := downShapes (rawShapes (mark d.k))
  fullA := downVec d.wideA
  fullQ := downVec Q
  anchor _ _ _ := 0
  lastTest c u := downLocal (lastCells (uFour c u))
  gateTest n := downLocal (lastCells (gateFour n))
  wholeTest k c u := downLocal (wholeCells (labelFour k c u))
  plain := downLocal plainC

abbrev AnchorTable := Option ℕ → Bool → Forest → SCell 20

def Cert.site (d : Cert) (Q : Vec Num) (a : AnchorTable) : Site (SCell 20) :=
  {d.bare Q with anchor := a}

/-- OPEN PREMISE. Cells of the anchor numbers at the turn size. The marker does not occur. -/
def AnchorCells (N : Finset Forest) (a : AnchorTable) : Prop :=
  ∀ k, Near k → ∀ c, ∀ u ∈ N, Holds (a k c u) (anchored k c u actual.point.2.1)

/-- `SiteRel` for the site of a certificate, with the actual vectors on the real side. -/
theorem Cert.siteRel {d : Cert} {B : Num} (bot : 1 ≤ baseValue actual.point.2.1) (g : d.Good)
    (ck : d.check B = true) {Q : Vec Num} {D : Num} (ok : d.detCheck Q D = true)
    {N : Finset Forest} (n : Needs N) {a : AnchorTable} (ha : AnchorCells N a) :
    SiteRel (rel := Holds) N (d.site Q a) (Promoted.blueSite d.real (fullAt d.real)) := by
  simp only [Cert.check,Bool.and_eq_true] at ck
  have small : d.real ≤ 1 := (g.inside.2.trans marker_half).le.trans (by norm_num)
  have sh := Table.shapes_sound (mark_sound d.k) small ck.1
  obtain ⟨q,f⟩ := Cert.vectors bot g ok
  exact {
    needs := n
    K := downCoef_sound coef_sound
    t := down_sound time_sound
    red := downRed_sound g.facts.red
    shapes := downShapes_sound sh
    fullA := downVec_sound f
    fullQ := downVec_sound q
    anchor := ha
    lastTest := fun c u _ ↦ downLocal_sound (last_sound (u_reads c u))
    gateTest := fun j _ ↦ downLocal_sound (last_sound (gate_reads j))
    wholeTest := fun k _ c u _ ↦ downLocal_sound (whole_sound (label_reads k c u))
    plain := downLocal_sound plain_sound }

/-! ## 6. The five guards -/

/-- No guard reads an anchor, so one evaluation per slice covers every menu and every anchor table. -/
theorem pass_site (d : Cert) (Q : Vec Num) (a : AnchorTable) :
    Signed.slicePass (d.site Q a) = Signed.slicePass (d.bare Q) := rfl

/-- `SignedInputs` from a certificate. The red divisor is nonzero because its cell passes. -/
def Cert.inputs {m : Menu} {d : Cert} {B : Num} (bot : 1 ≤ baseValue actual.point.2.1)
    (g : d.Good) (ck : d.check B = true) {Q : Vec Num} {D : Num} (ok : d.detCheck Q D = true)
    {a : AnchorTable} (ha : AnchorCells m.labels a)
    (p : Signed.slicePass (d.bare Q) = true) {s : ℝ} (e : d.real = s) :
    Bind.SignedInputs m s (d.site Q a) :=
  have r := Cert.siteRel bot g ck ok (MenuNeeds.menu_needs m) ha
  have v : Signed.slicePass (d.site Q a) = true := (pass_site d Q a).trans p
  have b : BaseLaw d.real (fullAt d.real) (blueAt d.real) :=
    base_exact g.inside (Promoted.guard_ne (Signed.slice_guards v).1 r.red.div)
  { A := fullAt s
    N := m.labels
    menu := Finset.Subset.refl _
    cells := e ▸ r
    base := e ▸ b
    pass := v }

/-! Each of the three slice checks is a closed equality proved with `decide +kernel`. -/

theorem pass3500 : Signed.slicePass (cert3500.bare full3500) = true := by
  decide +kernel
theorem pass1900 : Signed.slicePass (cert1900.bare full1900) = true := by
  decide +kernel
theorem pass4870 : Signed.slicePass (cert4870.bare full4870) = true := by
  decide +kernel

/-- Enclosures of the three blue vectors and the exact marker values at the three slices. -/
theorem link_three :
    (VecRel Holds full1900 (vec (blueAt cert1900.real)) ∧
      VecRel Holds full3500 (vec (blueAt cert3500.real)) ∧
      VecRel Holds full4870 (vec (blueAt cert4870.real))) ∧
    (cert1900.real = 19/100 ∧ cert3500.real = 7/20 ∧ cert4870.real = 487/1000) :=
  ⟨⟨(Cert.vectors base_value.2 good1900 det_ok.2.1).1,(Cert.vectors base_value.2 good3500 det_ok.1).1,
      (Cert.vectors base_value.2 good4870 det_ok.2.2).1⟩,
    by norm_num [Cert.real,cert1900],by norm_num [Cert.real,cert3500],
    by norm_num [Cert.real,cert4870]⟩

/-- All twelve source premises from one anchor table. `AnchorCells` is the only premise. -/
def threeInputs {m : Menu} {a : AnchorTable} (ha : AnchorCells m.labels a) :
    Bind.TwelveFacts m (Bind.tableOf (cert1900.site full1900 a))
      (Bind.tableOf (cert3500.site full3500 a)) (Bind.tableOf (cert4870.site full4870 a)) :=
  Bind.signedTwelve
    (Cert.inputs base_value.2 good1900 ok1900 det_ok.2.1 ha pass1900 link_three.2.1)
    (Cert.inputs base_value.2 good3500 ok3500 det_ok.1 ha pass3500 link_three.2.2.1)
    (Cert.inputs base_value.2 good4870 ok4870 det_ok.2.2 ha pass4870 link_three.2.2.2)

end
end Domino.Motif.Eight.Arith.Det

/-! ## 7. What the two signs say about the missing anchors -/

namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
open Trajectory (actual)
noncomputable section

/-- The pivots at every marker below the turn, from the certified rectangle and not from cells. -/
theorem pivots_below {s : ℝ} (hs : s ∈ Ioo 0 actual.marker) (k : Option ℕ) :
    (siteBlock k actual.point.2.1 s).Pivots := by
  have v := actual.cert.turn.value_strip (Ioo_subset_Icc_self hs)
  have bot := Arith.Det.base_value.2
  have hx : ((s,actual.point.2.1,markerValue actual.point.2.1 s) : Point) ∈ Station.rect :=
    ⟨⟨hs.1.le,Arith.Det.time_domain.1,bot.trans v.1⟩,
      ⟨(hs.2.trans Arith.Det.marker_half).le,Arith.Det.time_domain.2,
        v.2.trans Arith.Det.value_top⟩⟩
  have e : siteBlock k actual.point.2.1 s =
      frozenBlock k (s,actual.point.2.1,markerValue actual.point.2.1 s) :=
    (actual.cert.turn.marker_block actual.cert.off hs (Station.safe_rect.safe hx) k).self_of_nhds
  rw [e]
  exact Station.pivotsRect8 hx k

/-- The undepthed divisor vanishes between the near and the far slice. At such a marker every
undepthed promoted anchor is an explicit number. Uniqueness of the marker is not claimed. -/
theorem undepthed_site : ∃ s ∈ Ioo (7/20 : ℝ) (487/1000),
    siteDiv none actual.point.2.1 s = 0 ∧
      ∀ a c, anchored none true (node c a) actual.point.2.1 =
        chosen.J s actual.point.2.1 ((siteBlock none actual.point.2.1 s).solve
          (sourceVector none a c s actual.point.2.1) 0)/chosen.cs s actual.point.2.1 := by
  have far := Bind.slices_inside.2.2.2
  have sub (s : ℝ) (hs : s ∈ Icc (7/20 : ℝ) (487/1000)) : s ∈ Ioo 0 actual.marker :=
    ⟨lt_of_lt_of_le (by norm_num) hs.1,hs.2.trans_lt far⟩
  have ct : ContinuousOn (siteDiv none actual.point.2.1) (Icc (7/20) (487/1000)) := by
    intro s hs
    have j := actual.cert.turn.end_block actual.cert.off (sub s hs) none
    have d : AnalyticAt ℝ (siteDiv none actual.point.2.1) s :=
      (redDiv_analytic actual.point.2.1 (sub s hs).1).sub
        (analytic_J (j.solve (pivots_below (sub s hs) none) zeroSix 1) actual.point.2.1)
    exact d.continuousAt.continuousWithinAt
  have low := Arith.Det.near_negative
  have high := Arith.Det.far_positive
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc (show (7/20 : ℝ) ≤ 487/1000 by norm_num) ct
    (show 0 ∈ Icc (siteDiv none actual.point.2.1 (7/20)) (siteDiv none actual.point.2.1 (487/1000))
      from ⟨low.le,high.le⟩)
  refine ⟨s,⟨hs.1.lt_of_ne ?_,hs.2.lt_of_ne ?_⟩,e,fun a c ↦ ?_⟩
  · exact fun z ↦ low.ne ((congrArg (siteDiv none actual.point.2.1) z).trans e)
  · exact fun z ↦ high.ne (e.symm.trans (congrArg (siteDiv none actual.point.2.1) z))
  exact actual.cert.turn.end_cancel actual.cert.off (sub s hs) none a c
    (pivots_below (sub s hs) none) e

/-- The promoted empty label never occurs, so its six anchors are zero. -/
theorem v_blank (d : ℕ) : vEvent true nil d = 0 := by
  funext f
  induction f with
  | nil => rfl
  | node c f _ ih =>
    rw [vEvent,ih]
    simp [uEvent,censor_nil]

theorem anchor_blank (k : Option ℕ) (t : ℝ) : anchored k true nil t = 0 := by
  have e : labelObs k true nil = 0 := by
    cases k with
    | none =>
      funext a
      simp [labelObs,uEvent,censor_nil]
    | some d => exact v_blank d
  simp [anchored,e]

/-- At any interior marker the red equation relates the unpromoted empty anchor to the pure value. No anchor cell is
used. Only the anchor factor on the left is independent of `s`. -/
theorem anchor_unit {s : ℝ} (hs : s ∈ Ioo 0 actual.marker) :
    chosen.cs s actual.point.2.1*anchored none false nil actual.point.2.1 =
      1-redDiv actual.point.2.1 s*pureValue s actual.point.2.1 := by
  have r := (actual.cert.turn.end_red actual.cert.off hs none false nil).value
  rw [actual.cert.turn.end_blank actual.cert.off hs,blank_blue] at r
  have j : chosen.J s actual.point.2.1 unitSix = 1 := by simp [Weights.J,unitSix]
  change redDiv actual.point.2.1 s*pureValue s actual.point.2.1 =
    chosen.J s actual.point.2.1 unitSix-
      chosen.cs s actual.point.2.1*anchored none false nil actual.point.2.1 at r
  rw [j] at r
  linear_combination r

/-- At the low slice `redDiv` is negative and `chosen.cs` is positive, giving a positive empty unpromoted anchor. -/
theorem anchor_unit_pos : 0 < anchored none false nil actual.point.2.1 := by
  have hs := Bind.slices_inside.1
  have v := actual.cert.turn.value_strip (Ioo_subset_Icc_self hs)
  have hx : ((19/100,actual.point.2.1,markerValue actual.point.2.1 (19/100)) : Point) ∈
      Station.rect :=
    ⟨⟨hs.1.le,Arith.Det.time_domain.1,Arith.Det.base_value.2.trans v.1⟩,
      ⟨(hs.2.trans Arith.Det.marker_half).le,Arith.Det.time_domain.2,
        v.2.trans Arith.Det.value_top⟩⟩
  have p : 0 ≤ pureValue (19/100) actual.point.2.1 := (Station.pure_range hx).1
  have c : 0 < chosen.cs (19/100) actual.point.2.1 := by
    unfold Weights.cs
    exact mul_pos (mul_pos x_pos actual.cert.turn.size_pos) (by norm_num)
  have q := mul_nonpos_of_nonpos_of_nonneg Arith.Signed.red_flip.1.le p
  refine (mul_pos_iff_of_pos_left c).mp ?_
  rw [anchor_unit hs]
  linarith

end
end Domino.Motif.Eight

/-! ## 8. The premise split into its rows -/

namespace Domino.Motif.Eight.Arith.Det
open Forest
open Trajectory (actual)

/-- What is left of `AnchorCells`: the unpromoted rows, and the promoted rows at nonempty labels.
The six promoted cells of the empty label may be zero. -/
theorem anchorCells_of {N : Finset Forest} {a : AnchorTable}
    (plain : ∀ k, Near k → ∀ u ∈ N, Holds (a k false u) (anchored k false u actual.point.2.1))
    (marked : ∀ k, Near k → ∀ u ∈ N, u ≠ .nil →
      Holds (a k true u) (anchored k true u actual.point.2.1))
    (blank : ∀ k, Near k → a k true .nil = 0) : AnchorCells N a := by
  intro k n c u hu
  cases c with
  | false => exact plain k n u hu
  | true =>
    by_cases e : u = .nil
    · rw [e,blank k n,anchor_blank]
      exact (cellSound 20).zero
    exact marked k n u hu e

end Domino.Motif.Eight.Arith.Det
