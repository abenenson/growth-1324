module

public import Growth1324.Lower.Analytic.Slope.Packed.Cells.OtherSites
public import Growth1324.Lower.Analytic.Slope.Packed.Line.AllRows

/-! # The constants of the line site

The site is the marker itself, so the lemmas for markers below the marker do not apply. The full vectors are read
along the axis line, where they are functions of the tangent and need no sum. `line_env` yields `LineEnv`. For `LineNils` see `LineNil.nils_ready` in `Line.EmptyLabel`. The Booleans
are evaluated in `Growth1324.Lower.Analytic.Slope.Packed.Line.ConstantTests` and `Growth1324.Lower.Analytic.Slope.Packed.Line.EmptyLabelTests`. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial
open Trajectory (actual axisLine actualSpeed speedRead lineCenter lineSpeed)
open Checker.Direct.Cuts (nodes)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. The frame at the marker -/

/-- `frame_rel` for any site below one. Only the cut formula uses the site. -/
theorem frame_near {β : Type} [Ops β] {con : Num → β} {var : β} {test : β → Bool} {rel : β → (ℝ → ℝ) → Prop}
    {safe : β → Prop} {s : ℝ} (G : Germ s con var test rel safe) (hs : s < 1)
    (g : frameTest con var test = true) : FrameRel rel (frameOf con var) := by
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
    filter_upwards [gt_mem_nhds hs] with y hy
    exact cut_real time_domain hy.le
  exact {
    K := K
    t := t
    u := G.con reds_sound.u
    base := G.con base_value.1
    red := H.redRel K G.var t (G.test gx) (G.test gs)
    shapes := shapes_lift ▸ H.shapesRel K.y t pv cv
    put := fun h ↦ ⟨G.con h.j,G.con h.e,G.con h.h,G.con h.b,G.con h.a,G.con h.i,G.con h.o⟩ }

theorem marker_one : actual.marker < 1 := marker_half.trans (by norm_num)

def lineF : Frame (Ser 2 Num) := frameOf Det.con (Det.var markerBox)

/-- The slope of the axis line, from the same interval cell with 12 digits. -/
def speedBox : Num := ⟨⟨3513095112231*10^19,3513095113111*10^19,true⟩⟩

theorem speed_sound : Holds speedBox actual.slope := by
  have h := actualSpeed
  rw [speedRead.2.1] at h
  obtain ⟨u,v⟩ := h.mem
  refine ⟨rfl,?_⟩
  norm_num [Compact.Cell.Holds,Compact.scale,speedBox] at u v ⊢
  constructor <;> linarith only [u,v]

/-- The vertical coordinate of the axis line. -/
def lineV : Ser 2 Num := ⟨[valueBox,speedBox]⟩

theorem line_vertical : Taylor 2 actual.marker lineV fun y ↦ (axisLine y).2.2 := by
  refine ⟨?_,fun i hi ↦ ?_⟩
  · change AnalyticAt ℝ (fun y ↦ actual.point.2.2+(y-actual.marker)*actual.slope) actual.marker
    exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul analyticAt_const)
  match i, hi with
  | 0, _ =>
    rw [tay_zero,lineCenter]
    exact value_sound
  | 1, _ =>
    have d : HasDerivAt (fun y ↦ (axisLine y).2.2) actual.slope actual.marker := lineSpeed.snd.snd
    have e : tay (fun y ↦ (axisLine y).2.2) actual.marker 1 = actual.slope := by
      simp [tay,iteratedDeriv_one,d.deriv]
    rw [e]
    exact speed_sound

theorem lineGerm : Germ actual.marker (Det.con (n := 2)) (Det.var markerBox) serTest
    (Taylor (n := 2) 2 actual.marker) (fun b ↦ (b.co 0).Safe) := serGerm le_rfl two_pos marker_sound

theorem line_frame (g : frameTest Det.con (Det.var (n := 2) markerBox) serTest = true) :
    FrameRel (Taylor (n := 2) 2 actual.marker) lineF := frame_near lineGerm marker_one g

theorem line_full (f : FrameRel (Taylor (n := 2) 2 actual.marker) lineF)
    (g : lineF.solves serTest lineV = true) :
    VecRel (Taylor 2 actual.marker) (lineF.fullQ lineV) (lift fun y ↦ fullQ (axisLine y)) ∧
      VecRel (Taylor 2 actual.marker) (lineF.fullA lineV) (lift fun y ↦ fullA (axisLine y)) := by
  have S := solves_safe lineGerm g
  have l := last_rel lineGerm f plain_sound
  have w := whole_rel lineGerm f plain_sound
  constructor
  · have r := fullRel lineGerm.sound f.K f.t f.u line_vertical l w S
    rw [lift_full] at r
    exact r
  have r := lineGerm.sound.vrestore f.K.y f.t line_vertical
    (completeRel lineGerm.sound f.K f.t f.u line_vertical l w S)
  rw [lift_complete] at r
  exact r

/-! ## 2. The empty label at the depths, along the line -/

/-- One depth. `b` is the cell of the anchor of the empty label there. -/
def lineJoin (b : Num) (Q : Vec (Ser 2 Num)) (d : ℕ) : Trip (Ser 2 Num) :=
  let W := ((lineF.fullA lineV).cat Q).scale lineF.t
  ⟨reroot lineF.K.y lineF.t lineF.red (Det.con b) W,W,upOf lineF.K lineF.t W
    (((lineF.fullA lineV).cat (lineF.last (lastCells (gateFour d)))).plus
      (lineF.whole (wholeCells (labelFour (some d) false .nil))))⟩

def lineDeep (b : ℕ → Num) : ℕ → Trip (Ser 2 Num)
  | 0 => lineJoin (b 0) (lineF.fullQ lineV) 0
  | d+1 => lineJoin (b (d+1)) (lineDeep b d).K (d+1)

theorem lift_reroot (A : ℝ → Six) (v t : ℝ) (ht : t = τ) :
    reroot coefF.y (fun _ ↦ t) redF (fun _ ↦ v) (lift A) = lift fun y ↦ Eight.reroot y t v (A y) := by
  subst ht
  rfl

theorem line_join (f : FrameRel (Taylor (n := 2) 2 actual.marker) lineF) (g : lineF.solves serTest lineV = true)
    (gd : safeB (lineF.red.div.co 0) = true) {d : ℕ} {b : Num} (hb : Holds b (anchored (some d) false .nil τ))
    {Q : Vec (Ser 2 Num)} {B : ℝ → Six} (hQ : VecRel (Taylor 2 actual.marker) Q (lift B)) :
    VecRel (Taylor 2 actual.marker) (lineJoin b Q d).A (lift fun y ↦ (stepModel (axisLine y) d (B y)).A) ∧
      VecRel (Taylor 2 actual.marker) (lineJoin b Q d).K (lift fun y ↦ (stepModel (axisLine y) d (B y)).K) := by
  have H := lineGerm.sound
  have A := (line_full f g).2
  have W := H.vscale f.t (H.vcat A hQ)
  rw [lift_cat,lift_scale] at W
  constructor
  · have r := H.rerootRel f.K.y f.t (con_sound (n := 2) (m := 2) (s := actual.marker) hb) f.red
      (safeB_iff.mp gd) W
    rw [lift_reroot _ _ _ rfl] at r
    exact r
  have e := H.upRel f.K f.t W (H.vplus (H.vcat A (last_rel lineGerm f (last_sound (gate_reads d))))
    (whole_rel lineGerm f (whole_sound (label_reads (some d) false .nil))))
  rw [lift_cat,lift_plus,lift_up] at e
  exact e

theorem line_deep (f : FrameRel (Taylor (n := 2) 2 actual.marker) lineF) (g : lineF.solves serTest lineV = true)
    (gd : safeB (lineF.red.div.co 0) = true) {b : ℕ → Num}
    (hb : ∀ d, Holds (b d) (anchored (some d) false .nil τ)) (d : ℕ) :
    VecRel (Taylor 2 actual.marker) (lineDeep b d).A (lift fun y ↦ (depthModel (axisLine y) d).A) ∧
      VecRel (Taylor 2 actual.marker) (lineDeep b d).K (lift fun y ↦ (depthModel (axisLine y) d).K) := by
  induction d with
  | zero => exact line_join f g gd (hb 0) (line_full f g).1
  | succ d ih => exact line_join f g gd (hb (d+1)) ih.2

/-! ## 3. The Booleans -/

/-- The tests of the frame, of the four pivots and of the divisor. -/
def lineSafe : Bool :=
  frameTest Det.con (Det.var (n := 2) markerBox) serTest &&
    (lineF.solves serTest lineV && safeB (lineF.red.div.co 0))

/-- The anchors of the empty label at the depths, from the red root. -/
def nilAnchor (d : ℕ) : Num := rootCell 19 (rootJet 18 scaleData) (some d) .nil

/-- A missing record is refused. -/
def lineNil (E : Env) (b : ℕ → Num) (d : ℕ) : Bool :=
  match E.nils[d]? with
  | none => false
  | some q => coversV 2 2 ((lineDeep b d).A.scale lineF.t) q.l

theorem lineNil_sound (P : PackLaws) (safe : lineSafe = true) {E : Env} {b : ℕ → Num}
    (hb : ∀ d, Holds (b d) (anchored (some d) false .nil τ)) (g : ∀ d < 5, lineNil E b d = true) :
    LineNils E := by
  simp only [lineSafe,Bool.and_eq_true] at safe
  intro d hd q hq
  have f := line_frame safe.1
  have c := g d hd
  unfold lineNil at c
  rw [hq] at c
  have r := lineGerm.sound.vscale f.t (line_deep f safe.2.1 safe.2.2 hb d).1
  rw [lift_scale] at r
  exact coversV_sound P le_rfl r c

theorem line_env (P : PackLaws) (safe : lineSafe = true) {E : Env} (len : E.l.p = par 2)
    (base : baseOk 2 lineF E.l = true) (last : lastOk 2 lineF E.l = true) (whole : wholeOk 2 lineF E.l = true)
    (unit : unitOk 2 lineF E.l = true) (inv : farInv 2 lineF E.l = true) : LineEnv E := by
  simp only [lineSafe,Bool.and_eq_true] at safe
  simp only [farInv,unitOk,Bool.and_eq_true] at inv unit
  have f := line_frame safe.1
  have H := lineGerm.sound
  have u : VecRel (Taylor 2 actual.marker) (Vec.unit : Vec (Ser 2 Num)) (lift fun _ ↦ unitSix) := H.vunit
  have p : VecRel (Taylor 2 actual.marker) lineF.shapes.pure (lift fun y ↦ pureSix y τ) := f.shapes.pure
  have r := H.vscale f.t p
  rw [lift_scale] at r
  exact {
    kit := kit_rel P two_pos (by norm_num) marker_sound f len base last whole
    unit := coversV_sound P le_rfl u unit.1
    tpure := coversV_sound P le_rfl r unit.2
    inv := (inverse_rel P two_pos f.red.div inv.1 inv.2).2 }

end
end Domino.Motif.Eight.Arith.Pack
