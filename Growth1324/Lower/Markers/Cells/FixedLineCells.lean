module

public import Growth1324.Lower.Markers.Cells.MarkerTables
public import Growth1324.Lower.Markers.Cells.SourceBounds
public import Growth1324.Lower.Analytic.Turn.Grid.StationaryOutputs

/-! # Term cells for the anchor-zero total and for the anchor line

`Spatial.Tracks` asks for joint analyticity in marker, size and free value. The label anchors
are series evaluated at the endpoint size, where the library proves only one-sided flatness. So the
jets below follow the functions composed with `pin`, which freezes the size at its exact value.
Along `axisLine` this changes nothing, by `pin_line`. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Forest Station Spatial Arith Filter Topology
open Checker.Direct.Cuts (nodes)
noncomputable section

/-! ## 1. Freezing the size -/

def sizeT : ℝ := actual.point.2.1
def pin (z : Point) : Point := (z.1,sizeT,z.2.2)

theorem pin_line (r : ℝ) : pin (axisLine r) = axisLine r := rfl
theorem pin_center : pin actual.point = actual.point := rfl

def pinMap : Point →L[ℝ] Point :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((0 : Point →L[ℝ] ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem pin_deriv (z : Point) : HasFDerivAt pin pinMap z := by
  have a := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := z)
  have b : HasFDerivAt (fun _ : Point ↦ sizeT) (0 : Point →L[ℝ] ℝ) z :=
    hasFDerivAt_const sizeT z
  have c := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := z)
  exact a.prodMk (b.prodMk c)

theorem pin_part {F : Pilot.Fn} {z : Point} (h : DifferentiableAt ℝ F (pin z)) (i : Bool) :
    part i (fun y ↦ F (pin y)) z = part i F (pin z) := by
  have d := (h.hasFDerivAt.comp z (pin_deriv z)).fderiv
  change fderiv ℝ (F ∘ pin) z _ = fderiv ℝ F (pin z) _
  rw [d,ContinuousLinearMap.comp_apply]
  congr 1
  cases i <;> simp [pinMap]

/-- Every jet certificate of the library at the actual point survives freezing, unchanged. -/
theorem tracks_pin {p : ℕ} {u : Spatial.Jet p} {F : Pilot.Fn}
    (h : Spatial.Tracks actual.point u F) :
    Spatial.Tracks actual.point u (fun z ↦ F (pin z)) := by
  have near : ∀ᶠ z in 𝓝 actual.point, DifferentiableAt ℝ F (pin z) := by
    have c : Tendsto pin (𝓝 actual.point) (𝓝 actual.point) := by
      simpa only [pin_center] using (pin_deriv actual.point).continuousAt.tendsto
    exact c.eventually (h.an.eventually_analyticAt.mono fun _ a ↦ a.differentiableAt)
  have first (i : Bool) : part i (fun z ↦ F (pin z)) =ᶠ[𝓝 actual.point]
      fun z ↦ part i F (pin z) := near.mono fun z hz ↦ pin_part hz i
  have an : AnalyticAt ℝ pin actual.point :=
    analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd))
  have pa (i : Bool) : DifferentiableAt ℝ (part i F) (pin actual.point) := by
    have d : DifferentiableAt ℝ (fderiv ℝ F) actual.point := h.an.fderiv.differentiableAt
    change DifferentiableAt ℝ
      (fun x ↦ fderiv ℝ F x (if i then (1,0,0) else (0,0,1))) actual.point
    exact d.clm_apply (differentiableAt_const _)
  refine ⟨AnalyticAt.comp (g := F) h.an an,h.val,fun i ↦ ?_,fun i j ↦ ?_⟩
  · rw [(first i).eq_of_nhds]
    exact h.first i
  rw [(Pilot.part_congr j (first i)).eq_of_nhds,pin_part (pa i) j]
  exact h.second i j

/-! ## 2. Jets as an arithmetic -/

variable {p q : ℕ}

structure SJet (p : ℕ) where
  jet : Spatial.Jet p

instance : Ops (SJet p) where
  add a b := ⟨a.jet+b.jet⟩
  sub a b := ⟨a.jet-b.jet⟩
  mul a b := ⟨a.jet*b.jet⟩
  div a b := if 0 < b.jet.v.lo then ⟨a.jet/b.jet⟩ else ⟨(-a.jet)/(-b.jet)⟩
  zero := ⟨flat Compact.Cell.zero⟩
  one := ⟨flat Compact.Cell.one⟩

instance : Ops (Point → ℝ) where

abbrev SJet.Safe (a : SJet p) : Prop := 0 < a.jet.v.lo ∨ a.jet.v.hi < 0
def Follow (a : SJet p) (F : Point → ℝ) : Prop := Spatial.Tracks actual.point a.jet F

theorem jetSound (p : ℕ) : Sound (Follow (p := p)) SJet.Safe where
  zero := Spatial.fixed zeroBound
  one := Spatial.fixed oneBound
  add a b := Spatial.Tracks.add a b
  sub a b := Spatial.Tracks.sub a b
  mul a b := Spatial.Tracks.mul a b
  div {a b x y} s ha hb := by
    change Spatial.Tracks actual.point (SJet.jet (if 0 < b.jet.v.lo then
      (⟨a.jet/b.jet⟩ : SJet p) else ⟨(-a.jet)/(-b.jet)⟩)) (fun z ↦ x z/y z)
    by_cases k : 0 < b.jet.v.lo
    · rw [ite_eq_left k]
      exact Spatial.Tracks.div ha hb k
    rw [ite_eq_right k]
    have n : 0 < (-b.jet).v.lo := by
      change 0 < -b.jet.v.hi
      exact neg_pos.mpr (s.resolve_left k)
    exact ((Spatial.Tracks.neg ha).div (Spatial.Tracks.neg hb) n).transfer
      (Eventually.of_forall fun z ↦ neg_div_neg_eq _ _)

/-! ## 3. The frozen-size functions of the library -/

def rows (F : Point → Six) : Vec (Point → ℝ) :=
  ⟨fun z ↦ (F z).empty,fun z ↦ (F z).single,fun z ↦ (F z).val,fun z ↦ (F z).l,
    fun z ↦ (F z).tree,fun z ↦ (F z).ll⟩

def constLocal (w : Weights) : Local (Point → ℝ) :=
  ⟨fun _ ↦ w.j,fun _ ↦ w.e,fun _ ↦ w.h,fun _ ↦ w.b,fun _ ↦ w.a,fun _ ↦ w.i,fun _ ↦ w.o⟩

def pointSite : Arith.Site (Point → ℝ) where
  K := ⟨fun _ ↦ chosen.x,fun _ ↦ chosen.y,fun _ ↦ chosen.c,fun _ ↦ chosen.d,
    fun _ ↦ chosen.a,fun _ ↦ chosen.i,fun _ ↦ chosen.o,fun _ ↦ chosen.h,
    fun _ ↦ chosen.b,fun _ ↦ chosen.ell,fun _ ↦ chosen.m⟩
  s z := z.1
  t _ := sizeT
  red := ⟨fun z ↦ chosen.dl z.1 sizeT,fun z ↦ chosen.dt z.1 sizeT,
    fun z ↦ chosen.dll z.1 sizeT,fun z ↦ chosen.cs z.1 sizeT,fun z ↦ redDiv sizeT z.1⟩
  shapes := ⟨rows fun z ↦ pureSix z.1 sizeT,rows fun z ↦ leafSix z.1 sizeT,
    rows fun z ↦ oneSix z.1 sizeT,rows fun z ↦ twigSix z.1 sizeT,
    rows fun z ↦ twoSix z.1 sizeT⟩
  fullA := rows fun z ↦ fullA (pin z)
  fullQ := rows fun z ↦ fullQ (pin z)
  anchor k c u _ := anchored k c u sizeT
  lastTest c u := constLocal (lastPrices (uEvent c u))
  gateTest d := constLocal (lastPrices (gate d))
  wholeTest k c u := constLocal (wholePrices (labelObs k c u))
  plain := constLocal chosen

def tripRows (F : Point → Triple) : Trip (Point → ℝ) :=
  ⟨rows fun z ↦ (F z).A,rows fun z ↦ (F z).W,rows fun z ↦ (F z).K⟩

theorem depth_point (d : ℕ) :
    Arith.depth pointSite d = tripRows fun z ↦ depthModel (pin z) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Arith.depth,ih]
    rfl

/-- The generic recursion at functions is `exactModel` with the size frozen. -/
theorem exact_point (u : Forest) (k : Option ℕ) :
    Arith.states pointSite u k = tripRows fun z ↦ exactModel (pin z) k u := by
  induction u generalizing k with
  | nil =>
    cases k with
    | none => rfl
    | some d => exact depth_point d
  | node c a ic ia =>
    rw [Arith.states,ia k,ic none]
    rfl

/-! ### Promoted rows, with a free outer anchor -/

theorem splits_nodup (u : Forest) : (splits u).Nodup := by
  induction u with
  | nil => simp [splits]
  | node c f _ ih =>
    rw [splits,List.nodup_cons]
    refine ⟨by simp,List.Nodup.map (fun a b h ↦ ?_) ih⟩
    simp only [Prod.mk.injEq,Forest.node.injEq,true_and] at h
    exact Prod.ext h.1 h.2

theorem sum_rows {ι : Type} [DecidableEq ι] (L : List ι) (n : L.Nodup) (V : Point → ι → Six) :
    rows (fun z ↦ sumSix L.toFinset (V z)) = Vec.sum L fun i ↦ rows fun z ↦ V z i := by
  induction L with
  | nil =>
    have e (z : Point) : sumSix (([] : List ι).toFinset) (V z) = zeroSix := by
      unfold sumSix
      rw [List.toFinset_nil,Finset.sum_empty]
      rfl
    simp only [e]
    rfl
  | cons i L ih =>
    obtain ⟨no,n⟩ := List.nodup_cons.mp n
    have e (z : Point) : sumSix (i::L).toFinset (V z) =
        (V z i).plus (sumSix L.toFinset (V z)) := by
      unfold sumSix
      rw [List.toFinset_cons,Finset.sum_insert (by simpa using no)]
      rfl
    simp only [e]
    change (rows fun z ↦ V z i).plus (rows fun z ↦ sumSix L.toFinset (V z)) = _
    rw [ih n]
    rfl

theorem others_eq (k : Option ℕ) (u : Forest) :
    otherCuts k u = (others k u).toFinset ∧ (others k u).Nodup := by
  cases k with
  | none =>
    refine ⟨?_,(splits_nodup u).erase _⟩
    ext x
    simp only [otherCuts,others,Finset.mem_erase,List.mem_toFinset,
      (splits_nodup u).mem_erase_iff]
  | some _ => exact ⟨rfl,splits_nodup u⟩

/-- `promoteModel` with the outer anchor as an argument. The library's row is the value at
`anchored k true (node c a) z.2.1`; that is `rfl`. -/
def rowModel (b : ℝ) (z : Point) (k : Option ℕ) (a c : Forest) (get : Forest → Six) : Six :=
  let W := Eight.away (frozenBlock k z) z.1 b (frozenSource z k a c get)
  let A := Eight.reroot z.1 z.2.1 b W
  (W.scale chosen.x).plus
    (((A.cat (lastSix z.1 z.2.1)).plus (frozenVector z k a c)).scale z.2.1)

theorem rowModel_actual (z : Point) (k : Option ℕ) (a c : Forest) (get : Forest → Six) :
    rowModel (anchored k true (.node c a) z.2.1) z k a c get = promoteModel z k a c get := rfl

theorem known_point (k : Option ℕ) (a c : Forest) :
    known pointSite k a c = rows fun z ↦ frozenVector (pin z) k a c := by
  unfold known
  simp only [exact_point]
  have e := sum_rows (splits (.node c a)) (splits_nodup _) fun z x ↦
    (exactModel (pin z) k x.2).A.cat (lastLocal (lastPrices (uEvent true x.1)) z.1 sizeT)
  exact congrArg (fun v ↦ Vec.plus (Vec.plus _ v) _) e.symm

theorem source_point (k : Option ℕ) (a c : Forest) (get : Point → Forest → Six) :
    source pointSite k a c (fun u ↦ rows fun z ↦ get z u) =
      rows fun z ↦ frozenSource (pin z) k a c (get z) := by
  obtain ⟨e,n⟩ := others_eq k (.node c a)
  have s := sum_rows (others k (.node c a)) n fun z x ↦
    (exactModel (pin z) k x.2).A.cat (get z x.1)
  rw [← e] at s
  unfold source
  rw [known_point]
  simp only [exact_point]
  cases k <;> exact congrArg (fun v ↦ Vec.plus (Vec.plus _ (Vec.scale _ v)) _) s.symm

/-! The common tail, one step at a time. Each step is definitional for opaque vectors. -/

def blockRows (M : Point → Eight.Block) : Arith.Block (Point → ℝ) :=
  ⟨fun z ↦ (M z).t,rows fun z ↦ (M z).Q,rows fun z ↦ (M z).R,rows fun z ↦ (M z).Z⟩

theorem block_point (k : Option ℕ) :
    blockOf pointSite k = blockRows fun z ↦ frozenBlock k (pin z) := by
  cases k <;> rfl

theorem solve_rows (M : Point → Eight.Block) (B : Point → Six) (v : Point → ℝ) :
    (blockRows M).solve pointSite.K (rows B) v = rows fun z ↦ (M z).solve (B z) (v z) := rfl

theorem away_point (k : Option ℕ) (b : ℝ) (B : Point → Six) :
    (blockOf pointSite k).away pointSite.K pointSite.red (fun _ ↦ b) (rows B) =
      rows fun z ↦ Eight.away (frozenBlock k (pin z)) z.1 b (B z) := by
  have d : (blockRows fun z ↦ frozenBlock k (pin z)).divisor pointSite.K pointSite.red =
      fun z ↦ (frozenBlock k (pin z)).divisor z.1 := by
    unfold Arith.Block.divisor
    rw [show (Vec.zero : Vec (Point → ℝ)) = rows fun _ ↦ zeroSix from rfl,
      show (1 : Point → ℝ) = fun _ ↦ 1 from rfl,solve_rows]
    rfl
  have r : (blockRows fun z ↦ frozenBlock k (pin z)).rhs pointSite.K pointSite.red
      (rows B) (fun _ ↦ b) = fun z ↦ (frozenBlock k (pin z)).rhs z.1 (B z) b := by
    unfold Arith.Block.rhs
    rw [show (0 : Point → ℝ) = fun _ ↦ 0 from rfl,solve_rows]
    rfl
  unfold Arith.Block.away
  rw [block_point,d,r]
  exact solve_rows _ B fun z ↦
    (frozenBlock k (pin z)).rhs z.1 (B z) b/(frozenBlock k (pin z)).divisor z.1

theorem reroot_point (b : ℝ) (W : Point → Six) :
    Arith.reroot pointSite.K.y pointSite.t pointSite.red (fun _ ↦ b) (rows W) =
      rows fun z ↦ Eight.reroot z.1 sizeT b (W z) := rfl

theorem last_point : lastOf pointSite.K pointSite.plain pointSite.shapes =
    rows fun z ↦ lastSix z.1 sizeT := rfl

theorem tail_rows (W A L V : Point → Six) :
    upOf pointSite.K pointSite.t (rows W) (((rows A).cat (rows L)).plus (rows V)) =
      rows fun z ↦ ((W z).scale chosen.x).plus
        ((((A z).cat (L z)).plus (V z)).scale sizeT) := rfl

theorem core_rows (b : ℝ) (k : Option ℕ) (S V : Point → Six) :
    core pointSite k (fun _ ↦ b) (rows S) (rows V) = rows fun z ↦
      ((Eight.away (frozenBlock k (pin z)) z.1 b (S z)).scale chosen.x).plus
        ((((Eight.reroot z.1 sizeT b (Eight.away (frozenBlock k (pin z)) z.1 b (S z))).cat
          (lastSix z.1 sizeT)).plus (V z)).scale sizeT) := by
  dsimp only [core]
  rw [away_point,reroot_point,last_point,tail_rows]

theorem core_point (b : ℝ) (k : Option ℕ) (a c : Forest) (get : Point → Forest → Six) :
    core pointSite k (fun _ ↦ b) (source pointSite k a c fun u ↦ rows fun z ↦ get z u)
        (known pointSite k a c) =
      rows fun z ↦ rowModel b (pin z) k a c (get z) := by
  rw [source_point,known_point,core_rows]
  rfl

theorem prom_point (n : ℕ) (u : Forest) :
    promU pointSite n u = rows fun z ↦ promotedU (pin z) n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    cases u with
    | nil => rfl
    | node c a =>
      rw [promU,show promU pointSite n = fun u ↦ rows fun z ↦ promotedU (pin z) n u from
        funext ih]
      exact core_point _ none a c fun z ↦ promotedU (pin z) n

/-- One promoted row at outer anchor `b`. Inner undepthed rows keep their true anchors. -/
def rowSix (b : ℝ) (z : Point) (d : ℕ) : Forest → Six
  | .nil => zeroSix
  | .node c a => rowModel b z (some d) a c (promotedU z (nodes (.node c a)))

theorem row_point (b : ℝ) (d : ℕ) (u : Forest) :
    rowAt pointSite (fun _ ↦ b) d u = rows fun z ↦ rowSix b (pin z) d u := by
  cases u with
  | nil => rfl
  | node c a =>
    rw [rowAt,show promU pointSite (nodes (.node c a)) =
      fun u ↦ rows fun z ↦ promotedU (pin z) (nodes (.node c a)) u from funext (prom_point _)]
    exact core_point b (some d) a c fun z ↦ promotedU (pin z) (nodes (.node c a))

def gammaSix (z : Point) : Six :=
  let W := Eight.away (frozenBlock (some 0) z) z.1 1 zeroSix
  (W.scale chosen.x).plus
    ((((Eight.reroot z.1 z.2.1 1 W).cat (lastSix z.1 z.2.1)).plus zeroSix).scale z.2.1)

theorem gamma_point : gammaOf pointSite = rows fun z ↦ gammaSix (pin z) :=
  core_rows 1 (some 0) (fun _ ↦ zeroSix) fun _ ↦ zeroSix

/-! ## 4. From one jet to a value cell and a slope cell -/

/-- The slope along the line has BOTH partials. Dropping the second one is a false step. -/
def slopeCell (u : Spatial.Jet (12+q)) : Compact.Cell (12+q) := u.s+rescaleSpeed q*u.z

theorem line_value {u : Spatial.Jet p} {F : Pilot.Fn} (h : Spatial.Tracks actual.point u F) :
    Bound u.v (F (axisLine actual.marker)) := by
  rw [lineCenter]
  exact h.val

theorem line_deriv {u : Spatial.Jet p} {F : Pilot.Fn} (h : Spatial.Tracks actual.point u F) :
    HasDerivAt (fun r ↦ F (axisLine r))
      (part true F actual.point+actual.slope*part false F actual.point) actual.marker := by
  have k := h.an.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq actual.marker lineSpeed
    lineCenter.symm
  rw [linear,one_mul,zero_mul,add_zero] at k
  exact k

theorem line_slope {u : Spatial.Jet (12+q)} {F : Pilot.Fn}
    (h : Spatial.Tracks actual.point u F) :
    Bound (slopeCell u) (part true F actual.point+actual.slope*part false F actual.point) :=
  Bound.add (h.first true) (Bound.mul (scaledSpeed q) (h.first false))

def slot {β : Type} (v : Vec β) : Fin 6 → β := ![v.empty,v.single,v.val,v.l,v.tree,v.ll]

theorem slot_rel {a : Vec (SJet p)} {A : Vec (Point → ℝ)} (h : VecRel Follow a A) (i : Fin 6) :
    Follow (slot a i) (slot A i) := by
  fin_cases i
  · exact h.empty
  · exact h.single
  · exact h.val
  · exact h.l
  · exact h.tree
  exact h.ll

theorem slot_pack (F : Point → Six) (i : Fin 6) (z : Point) :
    slot (rows F) i z = coord6 (Eight.pack (F z)) i := by
  fin_cases i <;> rfl

def termsOf (a : Vec (SJet (12+q))) : Terms q :=
  ⟨fun i ↦ (slot a i).jet.v,fun i ↦ slopeCell (slot a i).jet⟩

/-- One vector of jets gives all twelve cells along the line. -/
theorem termsBound {a : Vec (SJet (12+q))} {F : Point → Six}
    (h : VecRel Follow a (rows fun z ↦ F (pin z))) :
    TermFacts (termsOf a) (fun r ↦ Eight.pack (F (axisLine r))) := by
  have e (i : Fin 6) : feed (fun r ↦ Eight.pack (F (axisLine r))) i =
      fun r ↦ slot (rows fun z ↦ F (pin z)) i (axisLine r) := by
    funext r
    rw [slot_pack,pin_line]
    rfl
  refine ⟨fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [e]
    exact line_value (slot_rel h i)
  rw [e,(line_deriv (slot_rel h i)).deriv]
  exact line_slope (slot_rel h i)

/-! ## 5. The toll-weighted total -/

variable {m : Menu} (f : Frozen m)

def sumTerms (I : Finset (ℕ × Forest)) (toll : ℕ × Forest → Compact.Cell (12+q))
    (a : ℕ × Forest → Vec (SJet (12+q))) : Terms q :=
  ⟨fun i ↦ collect I fun j ↦ toll j*(termsOf (a j)).val i,
    fun i ↦ collect I fun j ↦ toll j*(termsOf (a j)).slope i⟩

theorem coord_sum {ι : Type} (I : Finset ι) (c : ι → ℝ) (A : ι → Packed) (i : Fin 6) :
    coord6 (∑ j ∈ I, c j • A j) i = ∑ j ∈ I, c j*coord6 (A j) i := by
  fin_cases i <;> simp [coord6,Prod.fst_sum,Prod.snd_sum]

/-- Total of the promoted rows at outer anchor `b`, written out. -/
def rowTotal (b r : ℝ) : Packed :=
  ∑ j ∈ seenRows m, (f.rates j.1).toll j.2 • Eight.pack (rowSix b (axisLine r) j.1 j.2)

theorem totalBound {b : ℝ} {toll : ℕ × Forest → Compact.Cell (12+q)}
    {a : ℕ × Forest → Vec (SJet (12+q))}
    (ht : ∀ j ∈ seenRows m, Bound (toll j) ((f.rates j.1).toll j.2))
    (ha : ∀ j ∈ seenRows m, VecRel Follow (a j) (rows fun z ↦ rowSix b (pin z) j.1 j.2)) :
    TermFacts (sumTerms (seenRows m) toll a) (rowTotal f b) := by
  have e (i : Fin 6) : feed (rowTotal f b) i = fun r ↦ ∑ j ∈ seenRows m,
      (f.rates j.1).toll j.2*feed (fun r ↦ Eight.pack (rowSix b (axisLine r) j.1 j.2)) i r :=
    funext fun r ↦ coord_sum _ _ _ i
  have t (j) (hj : j ∈ seenRows m) := termsBound (F := fun z ↦ rowSix b z j.1 j.2) (ha j hj)
  have d (j) (hj : j ∈ seenRows m) (i : Fin 6) : DifferentiableAt ℝ
      (feed (fun r ↦ Eight.pack (rowSix b (axisLine r) j.1 j.2)) i) actual.marker := by
    have k := (line_deriv (slot_rel (ha j hj) i)).differentiableAt
    refine k.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [slot_pack,pin_line]
    rfl
  refine ⟨fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [e]
    exact collectBound fun j hj ↦ (ht j hj).mul ((t j hj).val i)
  have k := HasDerivAt.fun_sum fun j hj ↦
    ((d j hj i).hasDerivAt.const_mul ((f.rates j.1).toll j.2))
  rw [e,k.deriv]
  exact collectBound fun j hj ↦ (ht j hj).mul ((t j hj).slope i)

/-! ## 6. The two families asked for -/

/-- Two seams with the bridge: its definitions of `gammaV` and `atAnchor` against the row
formulas here. `bridgeShape` below proves both, so this is not an open premise. -/
structure BridgeShape : Prop where
  gamma : ∀ r, gammaV (axisLine r) = Eight.pack (gammaSix (axisLine r))
  zero : ∀ r, atAnchor f 0 r = rowTotal f 0 r

/-- `gammaV` is the common map at zero source, unit anchor and zero known vector. -/
theorem gammaV_eq (z : Point) : gammaV z = Eight.pack (gammaSix z) := rfl

/-- One row at outer anchor `b` is the common map at that row's own source and known vector. -/
theorem rowSix_linear (b : ℝ) (z : Point) (d : ℕ) {u : Forest} (hu : u ≠ .nil) :
    Eight.pack (rowSix b z d u) =
      promoted_linear z (Eight.pack (rowB z d u),b,Eight.pack (rowF z d u)) := by
  cases u with
  | nil => exact (hu rfl).elim
  | node c a => rfl

theorem rowInput_at (b : ℝ) (z : Point) :
    tollSum f (fun d u ↦ ((Eight.pack (rowB z d u),b,Eight.pack (rowF z d u)) : VInput)) =
      (Eight.pack (weightedB f z),tollSum f (fun _ _ ↦ b),Eight.pack (weightedF f z)) := by
  apply Prod.ext
  · simp only [tollSum,Prod.fst_sum,Prod.smul_fst]
    rfl
  apply Prod.ext
  · simp only [tollSum,Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst]
  · simp only [tollSum,Prod.snd_sum,Prod.smul_snd]
    rfl

/-- The rows at a common outer anchor `b` add up to the bridge's solve at the toll-weighted
total of `b`, NOT at `b`. The two agree at zero, which is the only case used. -/
theorem rowTotal_anchor (b r : ℝ) :
    rowTotal f b r = atAnchor f (tollSum f fun _ _ ↦ b) r := by
  have e : rowTotal f b r = tollSum f (fun d u ↦ promoted_linear (axisLine r)
      (Eight.pack (rowB (axisLine r) d u),b,Eight.pack (rowF (axisLine r) d u))) := by
    rw [rowTotal,seenRows,Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
    dsimp only
    rw [rowSix_linear b _ d (Finset.mem_erase.mp hu).1]
  rw [e,← toll_map,rowInput_at]
  rfl

/-- Both seams hold at the exact definitions of the bridge, for every frozen law. -/
theorem bridgeShape : BridgeShape f where
  gamma _ := rfl
  zero r := by
    rw [rowTotal_anchor]
    congr 1
    simp only [tollSum,smul_zero,Finset.sum_const_zero]

/-- Jets supplied at the actual point: scalars, full vectors, anchors and seven guards. -/
structure JetFacts (N : Finset Forest) (z : Arith.Site (SJet (12+q))) : Prop where
  site : SiteRel (rel := Follow) N z pointSite
  red : z.red.div.Safe
  common : (blockOf z none).Safe z.K SJet.Safe z.red
  depth : ∀ d < 5, (blockOf z (some d)).Safe z.K SJet.Safe z.red

variable {f} {N : Finset Forest} {z : Arith.Site (SJet (12+q))}

theorem gammaTerms (h : JetFacts N z) (b : BridgeShape f) :
    TermFacts (termsOf (gammaOf z)) gammaLine := by
  have v := (jetSound (12+q)).gammaRel h.site h.red h.depth
  rw [gamma_point] at v
  have e : gammaLine = fun r ↦ Eight.pack (gammaSix (axisLine r)) := funext b.gamma
  rw [e]
  exact termsBound v

theorem zeroTerms (h : JetFacts N z) (b : BridgeShape f) (sub : m.labels ⊆ N)
    {toll : ℕ × Forest → Compact.Cell (12+q)}
    (ht : ∀ j ∈ seenRows m, Bound (toll j) ((f.rates j.1).toll j.2)) :
    TermFacts (sumTerms (seenRows m) toll fun j ↦ rowAt z 0 j.1 j.2) (atAnchor f 0) := by
  rw [show atAnchor f 0 = rowTotal f 0 from funext b.zero]
  refine totalBound f ht fun j hj ↦ ?_
  obtain ⟨hd,hu⟩ := Finset.mem_product.mp hj
  have v := (jetSound (12+q)).rowRel h.site h.red h.common h.depth (jetSound (12+q)).zero
    (Finset.mem_range.mp hd) j.2 (sub (Finset.mem_erase.mp hu).2)
  rwa [show (0 : Point → ℝ) = fun _ ↦ 0 from rfl,row_point] at v

end
end Domino.Motif.Eight.Trajectory

/-! ## 7. Both term families and all twelve source cells at the one law -/

namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

variable {m : Menu} (P : LawPacket m)

/-- Apply `promoted_of_line` to obtain the joined term bounds for the finite law. -/
theorem promoted_terms (g : readyTicks m P.rates.rate = true)
    {low near far : SliceTable 20} (h : TwelveFacts m low near far) {N : Finset Forest}
    {z : Arith.Site (SJet (12+8))} (j : JetFacts N z) (b : BridgeShape P.law) (sub : m.labels ⊆ N) :
    TermFacts (joinTerms
      (tightOf (sourceCell m P.rates.rate low) (sourceCell m P.rates.rate near)
        (sourceCell m P.rates.rate far))
      (sumTerms (seenRows m) (fun j ↦ (fromTicks P.rates.rate j.1 j.2).toll)
        fun j ↦ rowAt z 0 j.1 j.2)
      (termsOf (gammaOf z))) (promotedTotal P.law) := by
  obtain ⟨a,c,d⟩ := twelve P g h
  exact promoted_of_line P.law (tightBound P.law a c d)
    (zeroTerms j b sub fun j hj ↦ tickToll P.law P.binds hj
      (P.guard g (mem_product.mp hj).1 (mem_product.mp hj).2)) (gammaTerms j b)

end
end Domino.Motif.Bind
