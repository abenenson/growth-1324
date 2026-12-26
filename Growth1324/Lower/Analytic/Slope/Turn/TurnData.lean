module

public import Growth1324.Lower.Markers.Cells.FixedLineCells
public import Growth1324.Lower.Analytic.Labels.Values.ValueSeries

/-! # The label-free site at the turn

`JetFacts` asks for jets at the actual point of every quantity of `pointSite`. Only the slot `anchor` of
that site depends on a table. The other slots come from constants, the marker and the value coordinate
through the generic state and value formulas, evaluated here at jets.

* Section 1: constants, marker and value as jets. Constants are rounded outward to 20 digits.
* Section 2: the same formulas on functions of the point are the slots of `pointSite`.
* Section 3: the site, and one closed Boolean `turnTest` for all guards. No label and no anchor occurs in it.
* Section 4: `JetFacts` from `Det.AnchorCells`.

The data definitions `Det.frameOf`, `Det.frameTest`, `Det.Frame.solves`, `Det.Frame.fullA` and `Det.Frame.fullQ`
are the ones of `Growth1324.Lower.Analytic.Labels.Values.ValueSeries`. Its `Germ` relation is about curves below
the turn and is not used. No branch of the value is used either: `pointSite` has the free coordinate `z.2.2`. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Forest Weights Station Spatial Arith Filter Topology
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Constants, marker and value -/

/-- A constant, rounded outward from 31 to 20 digits. Both partials are zero. -/
def fixedJet (a : Det.Num) : SJet (12+8) := ⟨flat (Det.roundCell a.cell)⟩

theorem fixedJet_rel {a : Det.Num} {r : ℝ} (h : Arith.Holds a r) :
    Follow (fixedJet a) (fun _ ↦ r) := by
  have b : Bound (Det.roundCell a.cell) r := Det.down_sound h
  exact Spatial.fixed (x := actual.point) b

/-- The marker: partials `(1,0)`. -/
def turnMarker : SJet (12+8) := ⟨coordinate (Det.roundCell Det.markerBox.cell) true⟩
/-- The value coordinate: partials `(0,1)`. -/
def turnValue : SJet (12+8) := ⟨coordinate (Det.roundCell Det.valueBox.cell) false⟩

theorem turnMarker_rel : Follow turnMarker (fun z ↦ z.1) := by
  have b : Bound (Det.roundCell Det.markerBox.cell) actual.point.1 := Det.down_sound Det.marker_sound
  exact Spatial.marker (x := actual.point) b

theorem turnValue_rel : Follow turnValue (fun z ↦ z.2.2) := by
  have b : Bound (Det.roundCell Det.valueBox.cell) actual.point.2.2 := Det.down_sound Det.value_sound
  exact Spatial.free (x := actual.point) b

/-- The Boolean of the signed division guard of `SJet`. -/
def jetTest (a : SJet (12+8)) : Bool := decide a.Safe

theorem jetTest_iff {a : SJet (12+8)} : jetTest a = true ↔ a.Safe := decide_eq_true_iff

def turnFrame : Det.Frame (SJet (12+8)) := Det.frameOf fixedJet turnMarker

theorem turnCoef : CoefRel (rel := Follow) turnFrame.K pointSite.K :=
  have c := Det.coef_sound
  ⟨fixedJet_rel c.x,fixedJet_rel c.y,fixedJet_rel c.c,fixedJet_rel c.d,fixedJet_rel c.a,
    fixedJet_rel c.i,fixedJet_rel c.o,fixedJet_rel c.h,fixedJet_rel c.b,fixedJet_rel c.ell,
    fixedJet_rel c.m⟩

theorem turnSize : Follow turnFrame.t pointSite.t := fixedJet_rel Det.time_sound

/-- Seven prices of a local test. `constLocal`, `localR` and `localK` list them in the same order. -/
theorem turnPut {w : Local Det.Num} {p : Weights} (h : LocalRel (rel := Arith.Holds) w (localR p)) :
    LocalRel (rel := Follow) (turnFrame.put w) (constLocal p) :=
  ⟨fixedJet_rel h.j,fixedJet_rel h.e,fixedJet_rel h.h,fixedJet_rel h.b,fixedJet_rel h.a,
    fixedJet_rel h.i,fixedJet_rel h.o⟩

/-! ## 2. The formulas on functions of the point -/

def redsP : Det.Reds (Point → ℝ) :=
  ⟨fun _ ↦ Eight.u sizeT,fun _ ↦ Eight.k sizeT,fun _ ↦ deriv Eight.u sizeT,
    fun _ ↦ deriv Eight.k sizeT⟩

/-- The cut formula is `cutValue` for markers below one, hence near the turn. -/
theorem cutNear : Det.cutOf redsP (fun z ↦ z.1) (fun _ ↦ sizeT) =ᶠ[𝓝 actual.point]
    fun z ↦ cutValue z.1 sizeT := by
  filter_upwards [(continuous_fst.tendsto actual.point).eventually (gt_mem_nhds actualSmall)]
    with z hz
  exact Det.cut_real Det.time_domain hz.le

/-- The point version of `Det.shapes_lift`. The twig is not definitional. -/
theorem shapes_point : shapesOf pointSite.K.y pointSite.t (fun z ↦ pureValue z.1 sizeT)
    (fun z ↦ cutValue z.1 sizeT) = pointSite.shapes := by
  have e (g : Shapes ℝ → ℝ) : (fun z : Point ↦ g (shapesOf chosen.y sizeT (pureValue z.1 sizeT)
      (cutValue z.1 sizeT))) = fun z : Point ↦ g (shapesR z.1 sizeT) :=
    funext fun z ↦ congrArg g (shapes_formula z.1 sizeT)
  exact congrArg (fun V ↦ (⟨rows fun z ↦ pureSix z.1 sizeT,rows fun z ↦ leafSix z.1 sizeT,
    rows fun z ↦ oneSix z.1 sizeT,V,rows fun z ↦ twoSix z.1 sizeT⟩ : Shapes (Point → ℝ)))
    (Vec.ext (e fun s ↦ s.twig.empty) (e fun s ↦ s.twig.single) (e fun s ↦ s.twig.val)
      (e fun s ↦ s.twig.l) (e fun s ↦ s.twig.tree) (e fun s ↦ s.twig.ll))

/-- The point version of `Det.lift_full`, with the free value coordinate. -/
theorem full_point : Det.fullOf pointSite.K pointSite.t (fun _ ↦ Eight.u sizeT) (fun z ↦ z.2.2)
    (rows fun z ↦ lastSix z.1 sizeT) (rows fun z ↦ wholeSix z.1 sizeT) = pointSite.fullQ := by
  have e (g : Vec ℝ → ℝ) : (fun z : Point ↦ g (Det.fullOf coefR sizeT (Eight.u sizeT) z.2.2
      (vec (lastSix z.1 sizeT)) (vec (wholeSix z.1 sizeT)))) =
        fun z : Point ↦ g (vec (fullQ (pin z))) :=
    funext fun z ↦ congrArg g (Det.full_real z.1 sizeT z.2.2)
  exact Vec.ext (e Vec.empty) (e Vec.single) (e Vec.val) (e Vec.l) (e Vec.tree) (e Vec.ll)

/-- The point version of `Det.lift_complete`. -/
theorem complete_point : (Det.completeOf pointSite.K pointSite.t (fun _ ↦ Eight.u sizeT)
    (fun z ↦ z.2.2) (rows fun z ↦ lastSix z.1 sizeT) (rows fun z ↦ wholeSix z.1 sizeT)).restore
      pointSite.K.y pointSite.t (fun z ↦ z.2.2) = pointSite.fullA := by
  have e (g : Vec ℝ → ℝ) : (fun z : Point ↦ g ((Det.completeOf coefR sizeT (Eight.u sizeT) z.2.2
      (vec (lastSix z.1 sizeT)) (vec (wholeSix z.1 sizeT))).restore coefR.y sizeT z.2.2)) =
        fun z : Point ↦ g (vec (fullA (pin z))) :=
    funext fun z ↦ congrArg g (Det.fullA_real z.1 sizeT z.2.2)
  exact Vec.ext (e Vec.empty) (e Vec.single) (e Vec.val) (e Vec.l) (e Vec.tree) (e Vec.ll)

theorem turnReds : Det.RedsRel Follow (Det.redsK fixedJet) redsP :=
  have d := Det.reds_sound
  ⟨fixedJet_rel d.u,fixedJet_rel d.k,fixedJet_rel d.du,fixedJet_rel d.dk⟩

theorem turnPure (g : (Det.gapOf (Det.redsK fixedJet) turnMarker).Safe) :
    Follow (Det.pureOf (Det.redsK fixedJet) turnMarker) (fun z ↦ pureValue z.1 sizeT) :=
  Det.pureRel (jetSound (12+8)) turnReds turnMarker_rel g

theorem turnCut (g : (Det.gapOf (Det.redsK fixedJet) turnMarker).Safe) :
    Follow (Det.cutOf (Det.redsK fixedJet) turnMarker (fixedJet Det.timeC))
      (fun z ↦ cutValue z.1 sizeT) :=
  Spatial.Tracks.transfer (Det.cutRel (jetSound (12+8)) turnReds turnMarker_rel turnSize g) cutNear

/-- The frame field, opened by hand. Unification alone would unfold the cell arithmetic. -/
theorem turnRed_eq : turnFrame.red = redOf turnFrame.K turnMarker turnFrame.t := by
  dsimp only [turnFrame,Det.frameOf]

/-- The point version of `red_formula`. -/
theorem red_point : redOf pointSite.K (fun z ↦ z.1) pointSite.t = pointSite.red := by
  have e (g : Red ℝ → ℝ) : (fun z : Point ↦ g (redOf coefR z.1 sizeT)) =
      fun z : Point ↦ g (redR z.1 sizeT) := funext fun z ↦ congrArg g (red_formula z.1 sizeT)
  have ext {a b : Red (Point → ℝ)} (l : a.dl = b.dl) (t : a.dt = b.dt) (ll : a.dll = b.dll)
      (c : a.cs = b.cs) (d : a.div = b.div) : a = b := by
    cases a
    cases b
    cases l
    cases t
    cases ll
    cases c
    cases d
    rfl
  exact ext (e Red.dl) (e Red.dt) (e Red.dll) (e Red.cs) (e Red.div)

theorem turnRed (gx : turnFrame.K.x.Safe) (gs : turnMarker.Safe) :
    RedRel (rel := Follow) turnFrame.red pointSite.red := by
  rw [turnRed_eq,← red_point]
  exact (jetSound (12+8)).redRel turnCoef turnMarker_rel turnSize gx gs

theorem turnForms (g : (Det.gapOf (Det.redsK fixedJet) turnMarker).Safe) :
    ShapesRel (rel := Follow) turnFrame.shapes pointSite.shapes :=
  shapes_point ▸ (jetSound (12+8)).shapesRel turnCoef.y turnSize (turnPure g) (turnCut g)

/-- Red functional and shapes. Guards: `x`, the marker and the gap `1-k*s`. -/
theorem turnShapes (g : Det.frameTest fixedJet turnMarker jetTest = true) :
    RedRel (rel := Follow) turnFrame.red pointSite.red ∧
      ShapesRel (rel := Follow) turnFrame.shapes pointSite.shapes := by
  obtain ⟨gx,h⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨gs,gg⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨turnRed (jetTest_iff.mp gx) (jetTest_iff.mp gs),turnForms (jetTest_iff.mp gg)⟩

/-- Both full vectors at the turn, given the frame test and the four elimination pivot checks. -/
theorem turnFull (g : Det.frameTest fixedJet turnMarker jetTest = true)
    (s : turnFrame.solves jetTest turnValue = true) :
    VecRel Follow (turnFrame.fullQ turnValue) pointSite.fullQ ∧
      VecRel Follow (turnFrame.fullA turnValue) pointSite.fullA := by
  have sh := (turnShapes g).2
  have H := jetSound (12+8)
  have l : VecRel Follow (turnFrame.last Det.plainC) (rows fun z ↦ lastSix z.1 sizeT) :=
    H.lastRel turnCoef (turnPut Det.plain_sound) sh
  have w : VecRel Follow (turnFrame.whole Det.plainC) (rows fun z ↦ wholeSix z.1 sizeT) :=
    H.wholeRel turnCoef (turnPut Det.plain_sound) sh
  have e : Follow turnFrame.u (fun _ ↦ Eight.u sizeT) := fixedJet_rel Det.reds_sound.u
  have S : Det.SolveSafe turnFrame.K SJet.Safe turnFrame.t turnFrame.u turnValue
      (turnFrame.last Det.plainC) (turnFrame.whole Det.plainC) := by
    simp only [Det.Frame.solves,Bool.and_eq_true] at s
    obtain ⟨a,b,c,d⟩ := s
    exact ⟨jetTest_iff.mp a,jetTest_iff.mp b,jetTest_iff.mp c,jetTest_iff.mp d⟩
  constructor
  · rw [← full_point]
    exact Det.fullRel H turnCoef turnSize e turnValue_rel l w S
  rw [← complete_point]
  exact H.vrestore turnCoef.y turnSize turnValue_rel
    (Det.completeRel H turnCoef turnSize e turnValue_rel l w S)

/-! ## 3. The site and its closed test -/

/-- The table occurs in the slot `anchor` only. An anchor jet has zero partials: the size is frozen. -/
def turnSite (a : Det.AnchorTable) : Arith.Site (SJet (12+8)) where
  K := turnFrame.K
  s := turnMarker
  t := turnFrame.t
  red := turnFrame.red
  shapes := turnFrame.shapes
  fullA := turnFrame.fullA turnValue
  fullQ := turnFrame.fullQ turnValue
  anchor k c u := ⟨flat (a k c u).cell⟩
  lastTest c u := turnFrame.put (Det.lastCells (Det.uFour c u))
  gateTest d := turnFrame.put (Det.lastCells (Det.gateFour d))
  wholeTest k c u := turnFrame.put (Det.wholeCells (Det.labelFour k c u))
  plain := turnFrame.put Det.plainC

/-- The coupled block, built from the site with a dummy table. -/
def turnBlock (k : Option ℕ) : Arith.Block (SJet (12+8)) := blockOf (turnSite fun _ _ _ ↦ 0) k

/-- The block reads no anchor. -/
theorem turnBlock_eq (a : Det.AnchorTable) (k : Option ℕ) : blockOf (turnSite a) k = turnBlock k := by
  cases k <;> rfl

/-- All depths have the same block, so one test covers them. -/
theorem turnBlock_deep (d : ℕ) : turnBlock (some d) = turnBlock (some 0) := rfl

def blockTest (k : Option ℕ) : Bool :=
  jetTest ((turnBlock k).den turnFrame.K (turnBlock k).R.empty) &&
    (jetTest ((turnBlock k).valDen turnFrame.K) &&
      (jetTest ((turnBlock k).den turnFrame.K (turnBlock k).R.val) &&
        jetTest ((turnBlock k).divisor turnFrame.K turnFrame.red)))

/-- Every guard of `JetFacts` and of the site itself: 3 + 4 + 1 + 4 + 4 signed tests. Closed term. -/
def turnTest : Bool :=
  Det.frameTest fixedJet turnMarker jetTest && (turnFrame.solves jetTest turnValue &&
    (jetTest turnFrame.red.div && (blockTest none && blockTest (some 0))))

theorem turnBlock_safe (a : Det.AnchorTable) {k : Option ℕ} (h : blockTest k = true) :
    (blockOf (turnSite a) k).Safe (turnSite a).K SJet.Safe (turnSite a).red := by
  rw [turnBlock_eq a k]
  simp only [blockTest,Bool.and_eq_true] at h
  obtain ⟨o,v,i,d⟩ := h
  exact ⟨jetTest_iff.mp o,jetTest_iff.mp v,jetTest_iff.mp i,jetTest_iff.mp d⟩

/-! ## 4. `JetFacts` from the anchor cells -/

variable {N : Finset Forest} {a : Det.AnchorTable}

theorem turnRel (n : Needs N) (ha : Det.AnchorCells N a)
    (g : Det.frameTest fixedJet turnMarker jetTest = true)
    (s : turnFrame.solves jetTest turnValue = true) :
    SiteRel (rel := Follow) N (turnSite a) pointSite where
  needs := n
  K := turnCoef
  t := turnSize
  red := (turnShapes g).1
  shapes := (turnShapes g).2
  fullA := (turnFull g s).2
  fullQ := (turnFull g s).1
  anchor k near c u hu := by
    have b : Bound (a k c u).cell (anchored k c u actual.point.2.1) := ha k near c u hu
    exact Spatial.fixed (x := actual.point) b
  lastTest c u _ := turnPut (Det.last_sound (Det.u_reads c u))
  gateTest d _ := turnPut (Det.last_sound (Det.gate_reads d))
  wholeTest k _ c u _ := turnPut (Det.whole_sound (Det.label_reads k c u))
  plain := turnPut Det.plain_sound

/-- `JetFacts` for every label set with the closure `Needs`. The only table premise is `AnchorCells`. -/
theorem turnFacts (n : Needs N) (ha : Det.AnchorCells N a) (ok : turnTest = true) :
    JetFacts N (turnSite a) := by
  simp only [turnTest,Bool.and_eq_true] at ok
  obtain ⟨g,s,r,u,v⟩ := ok
  have deep (d : ℕ) : blockTest (some d) = true := by
    have e : blockTest (some d) = blockTest (some 0) := by
      unfold blockTest
      rw [turnBlock_deep d]
    exact e.trans v
  exact {
    site := turnRel n ha g s
    red := jetTest_iff.mp r
    common := turnBlock_safe a u
    depth := fun d _ ↦ turnBlock_safe a (deep d) }

end
end Domino.Motif.Eight.Trajectory
