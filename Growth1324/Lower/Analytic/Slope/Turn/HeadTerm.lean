module

public import Growth1324.Lower.Markers.Cells.FixedLineCells
public import Growth1324.Lower.Analytic.Slope.Test.RatioGuard
public import Growth1324.Lower.Analytic.Turn.Sources.CornerInputs

/-! # The head term from the site at the turn

`tickHead` is written with `fullA` and `fullW`, but a site stores `fullA` and `fullQ`. By
definition `fullQ` contains `chosen.x • fullW`, and the head uses `fullW` only through
`chosen.x*(offset-log chosen.x) • fullW`. So the head is a fixed multiple of `fullQ`, one
unit vector and a local remainder. No cell of `fullW` and no division is needed.

The remaining numbers are the offset, eleven logarithms of fixed ratios and the leaf charge. The site itself
is a premise here. `Growth1324.Lower.Analytic.Slope.Turn.HeadInteger` supplies the one at the turn. -/
@[expose] public section

/-! ## 1. The head formula over any arithmetic -/

namespace Domino.Motif.Eight.Arith
open Forest

section Head
variable {α ρ : Type} [Ops α] [Ops ρ]

/-- `c` multiplies the full child vector, `l` the unit vector, and `w` holds the remainder. -/
def headVec (Z : Site α) (c l : α) (w : Local α) : Vec α :=
  ((Z.fullQ.scale c).plus
    (((Z.fullA.cat (lastOf Z.K w Z.shapes)).plus (wholeOf Z.K w Z.shapes)).scale Z.t)).plus
    (Vec.unit.scale l)

/-- The five slots that `headVec` reads. No label set, no test and no anchor is among them. -/
structure HeadRel {rel : α → ρ → Prop} (z : Site α) (Z : Site ρ) : Prop where
  K : CoefRel (rel := rel) z.K Z.K
  t : rel z.t Z.t
  shapes : ShapesRel (rel := rel) z.shapes Z.shapes
  fullA : VecRel rel z.fullA Z.fullA
  fullQ : VecRel rel z.fullQ Z.fullQ

omit [Ops α] [Ops ρ] in
theorem SiteRel.toHead {rel : α → ρ → Prop} {N : Finset Forest} {z : Site α} {Z : Site ρ}
    (h : SiteRel (rel := rel) N z Z) : HeadRel (rel := rel) z Z :=
  ⟨h.K,h.t,h.shapes,h.fullA,h.fullQ⟩

/-- No guard appears, because the formula has no division. -/
theorem Sound.headRel {rel : α → ρ → Prop} {safe : α → Prop} (H : Sound rel safe)
    {z : Site α} {Z : Site ρ} (h : HeadRel (rel := rel) z Z)
    {c l : α} {C L : ρ} (hc : rel c C) (hl : rel l L) {w : Local α} {W : Local ρ}
    (hw : LocalRel (rel := rel) w W) :
    VecRel rel (headVec z c l w) (headVec Z C L W) :=
  H.vplus (H.vplus (H.vscale hc h.fullQ) (H.vscale h.t
    (H.vplus (H.vcat h.fullA (H.lastRel h.K hw h.shapes)) (H.wholeRel h.K hw h.shapes))))
    (H.vscale hl H.vunit)

end Head
end Domino.Motif.Eight.Arith

namespace Domino.Motif.Eight.Trajectory
open Forest Station Spatial Arith
noncomputable section

/-! ## 2. Exact algebra: remove `fullW` -/

/-- The weights `p` after `k` times the chosen weights is taken away. -/
def lessChosen (k : ℝ) (p : Weights) : Weights :=
  ⟨p.x-k*chosen.x,p.j-k*chosen.j,p.a-k*chosen.a,p.e-k*chosen.e,p.h-k*chosen.h,
    p.b-k*chosen.b,p.i-k*chosen.i,p.o-k*chosen.o⟩

/-- Separate the multiple of the `fullQ` expression from the local remainder and the scaled unit vector. -/
theorem finite_split (β k s t : ℝ) (p : Weights) (hx : p.x = chosen.x*k) (A W : Six) :
    finitePart β p s t A W =
      ((((W.scale chosen.x).plus (Six.withStart (1-chosen.x) t
          ((A.cat (lastSix s t)).plus (wholeSix s t)))).scale k).plus
        (((A.cat (lastLocal (lessChosen k p) s t)).plus
          (wholeLocal (lessChosen k p) s t)).scale t)).plus (unitSix.scale (β-k)) := by
  unfold finitePart lastLocal wholeLocal lastSix wholeSix
  generalize twoSix s t = K
  generalize twigSix s t = L
  generalize leafSix s t = M
  generalize pureSix s t = N
  generalize oneSix s t = R
  rw [hx]
  simp only [lessChosen,unitSix,Six.plus,Six.scale,Six.withStart,Six.cat,Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

/-- `r*log(x/r)`. It vanishes at the chosen `x`. -/
def drift (r : ℝ) : ℝ := r*(Real.log chosen.x-Real.log r)

/-- What is left of `headWeights β J` after `β-log x` times the chosen weights is removed.
Only the ratios `x/r` occur in `drift`. The logarithms of `x+j` and `x+e` themselves fail
`ratioGuard` against one, so they are never priced directly. -/
def headRest (β J : ℝ) : Weights where
  x := 0
  j := drift (chosen.x+chosen.j)+chosen.j*β
  a := drift chosen.y-drift (chosen.x+chosen.j)+chosen.a*β
  e := drift (chosen.x+chosen.e)+chosen.e*(β+β-Real.log chosen.y)
  h := drift (chosen.x+chosen.h)+chosen.h*(β+β+β-Real.log chosen.y-Real.log chosen.c)
  b := drift (chosen.x+chosen.b)+chosen.b*(β+β+β-Real.log chosen.d+J)
  i := drift chosen.c-drift (chosen.x+chosen.e)+chosen.i*(β+β-Real.log chosen.y)
  o := drift chosen.d-drift (chosen.x+chosen.j)+chosen.o*(β+β)

theorem head_rest (β J : ℝ) :
    lessChosen (β-Real.log chosen.x) (headWeights β J) = headRest β J := by
  simp only [lessChosen,headWeights,headRest,localCost,drift,Weights.y,Weights.c,Weights.d,
    Weights.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> ring

/-- The head at one point. Neither `fullW` nor a quotient occurs. -/
def headSix (β J : ℝ) (z : Point) : Six :=
  (((fullQ z).scale (β-Real.log chosen.x)).plus
    ((((fullA z).cat (lastLocal (headRest β J) z.1 z.2.1)).plus
      (wholeLocal (headRest β J) z.1 z.2.1)).scale z.2.1)).plus
    (unitSix.scale (Real.log chosen.x))

theorem finite_head (β J : ℝ) (z : Point) :
    finitePart β (headWeights β J) z.1 z.2.1 (fullA z) (fullW z) = headSix β J z := by
  have e := finite_split β (β-Real.log chosen.x) z.1 z.2.1 (headWeights β J) rfl
    (fullA z) (fullW z)
  rw [head_rest,sub_sub_cancel] at e
  exact e

theorem tickHead_six (t : Ticks) :
    tickHead t = fun r ↦ Eight.pack (headSix offset8 (leafCharge t) (axisLine r)) :=
  funext fun r ↦ congrArg Eight.pack (finite_head offset8 (leafCharge t) (axisLine r))

/-! ## 3. The formula at the frozen size -/

theorem last_rows (w : Weights) : lastOf pointSite.K (constLocal w) pointSite.shapes =
    rows fun z ↦ lastLocal w z.1 sizeT := rfl

theorem whole_rows (w : Weights) : wholeOf pointSite.K (constLocal w) pointSite.shapes =
    rows fun z ↦ wholeLocal w z.1 sizeT := rfl

theorem head_point (β J : ℝ) :
    headVec pointSite (fun _ ↦ β-Real.log chosen.x) (fun _ ↦ Real.log chosen.x)
      (constLocal (headRest β J)) = rows fun z ↦ headSix β J (pin z) := by
  unfold headVec
  rw [last_rows,whole_rows]
  rfl

/-! ## 4. Cells of the fixed numbers -/

/-- `actualBeta` at twenty digits. -/
def offsetCell : LogCell := ⟨-33295199895940146100,-33295199895940145700,true⟩

theorem offset_bound {m : Menu} {f : Frozen m} {t : Ticks} (h : Binds f t) :
    Bound offsetCell offset8 := by
  have e := actualBeta f h.base
  rw [offsetFixed h,abs_lt] at e
  refine ⟨rfl,?_⟩
  norm_num [Compact.Cell.Holds,offsetCell,Compact.scale]
  constructor <;> linarith only [e.1,e.2]

theorem wt_bound {n : ℤ} {r : ℝ} (e : r = (n:ℝ)/10000) : Bound (SourceBox.wt 20 n) r := by
  rw [e]
  exact SourceBox.weight (p := 20) (by norm_num) n

theorem log_bound {n : ℤ} {r : ℝ} (e : r = (n:ℝ)/10000) (g : ratioGuard n 10000 = true) :
    Bound (logTicks n 10000) (Real.log r) := by
  rw [e]
  simpa only [Int.cast_ofNat] using logSound g

def driftCell (n : ℤ) : LogCell := SourceBox.wt 20 n*logTicks 7265 n

theorem drift_bound {n : ℤ} {r : ℝ} (k : 0 < n) (e : r = (n:ℝ)/10000)
    (g : ratioGuard 7265 n = true) : Bound (driftCell n) (drift r) := by
  have p : (0:ℝ) < n := by exact_mod_cast k
  have l : Real.log chosen.x-Real.log ((n:ℝ)/10000) = Real.log (((7265:ℤ):ℝ)/n) := by
    rw [show chosen.x = 7265/10000 from rfl,
      ← Real.log_div (by norm_num) (show (n:ℝ)/10000 ≠ 0 from (div_pos p (by norm_num)).ne'),
      div_div_div_cancel_right₀ (by norm_num),Int.cast_ofNat]
  unfold drift
  rw [e,l]
  exact (SourceBox.weight (p := 20) (by norm_num) n).mul (logSound g)

/-- Cells of `headRest` at the offset, for a leaf cell `J`. Fields are in the order of `Local`. -/
def restCell (J : LogCell) : Local LogCell :=
  let B := offsetCell
  let ly := logTicks 7651 10000
  let lc := logTicks 7489 10000
  let ld := logTicks 6224 10000
  { j := driftCell 5161+SourceBox.wt 20 (-2104)*B
    e := driftCell 5684+SourceBox.wt 20 (-1581)*(B+B-ly)
    h := driftCell 6471+SourceBox.wt 20 (-794)*(B+B+B-ly-lc)
    b := driftCell 6539+SourceBox.wt 20 (-726)*(B+B+B-ld+J)
    a := driftCell 7651-driftCell 5161+SourceBox.wt 20 2490*B
    i := driftCell 7489-driftCell 5684+SourceBox.wt 20 1805*(B+B-ly)
    o := driftCell 6224-driftCell 5161+SourceBox.wt 20 1063*(B+B) }

/-- A number as a jet with zero derivatives. -/
def still (a : LogCell) : SJet (12+8) := ⟨flat a⟩

theorem still_follow {a : LogCell} {r : ℝ} (h : Bound a r) : Follow (still a) (fun _ ↦ r) :=
  Spatial.fixed h

def restJet (J : LogCell) : Local (SJet (12+8)) :=
  let w := restCell J
  ⟨still w.j,still w.e,still w.h,still w.b,still w.a,still w.i,still w.o⟩

theorem rest_rel {J : LogCell} {r : ℝ} (B : Bound offsetCell offset8) (hJ : Bound J r) :
    LocalRel (rel := Follow) (restJet J) (constLocal (headRest offset8 r)) := by
  have ly : Bound (logTicks 7651 10000) (Real.log chosen.y) :=
    log_bound (by norm_num [Weights.y,chosen]) (by decide +kernel)
  have lc : Bound (logTicks 7489 10000) (Real.log chosen.c) :=
    log_bound (by norm_num [Weights.c,chosen]) (by decide +kernel)
  have ld : Bound (logTicks 6224 10000) (Real.log chosen.d) :=
    log_bound (by norm_num [Weights.d,chosen]) (by decide +kernel)
  have dj : Bound (driftCell 5161) (drift (chosen.x+chosen.j)) :=
    drift_bound (by norm_num) (by norm_num [chosen]) (by decide +kernel)
  have de : Bound (driftCell 5684) (drift (chosen.x+chosen.e)) :=
    drift_bound (by norm_num) (by norm_num [chosen]) (by decide +kernel)
  have dh : Bound (driftCell 6471) (drift (chosen.x+chosen.h)) :=
    drift_bound (by norm_num) (by norm_num [chosen]) (by decide +kernel)
  have db : Bound (driftCell 6539) (drift (chosen.x+chosen.b)) :=
    drift_bound (by norm_num) (by norm_num [chosen]) (by decide +kernel)
  have dy : Bound (driftCell 7651) (drift chosen.y) :=
    drift_bound (by norm_num) (by norm_num [Weights.y,chosen]) (by decide +kernel)
  have dc : Bound (driftCell 7489) (drift chosen.c) :=
    drift_bound (by norm_num) (by norm_num [Weights.c,chosen]) (by decide +kernel)
  have dd : Bound (driftCell 6224) (drift chosen.d) :=
    drift_bound (by norm_num) (by norm_num [Weights.d,chosen]) (by decide +kernel)
  have wj : Bound (SourceBox.wt 20 (-2104)) chosen.j := wt_bound (by norm_num [chosen])
  have we : Bound (SourceBox.wt 20 (-1581)) chosen.e := wt_bound (by norm_num [chosen])
  have wh : Bound (SourceBox.wt 20 (-794)) chosen.h := wt_bound (by norm_num [chosen])
  have wb : Bound (SourceBox.wt 20 (-726)) chosen.b := wt_bound (by norm_num [chosen])
  have wa : Bound (SourceBox.wt 20 2490) chosen.a := wt_bound (by norm_num [chosen])
  have wi : Bound (SourceBox.wt 20 1805) chosen.i := wt_bound (by norm_num [chosen])
  have wo : Bound (SourceBox.wt 20 1063) chosen.o := wt_bound (by norm_num [chosen])
  have two := B.add B
  have three := two.add B
  exact {
    j := still_follow (dj.add (wj.mul B))
    e := still_follow (de.add (we.mul (two.sub ly)))
    h := still_follow (dh.add (wh.mul ((three.sub ly).sub lc)))
    b := still_follow (db.add (wb.mul ((three.sub ld).add hJ)))
    a := still_follow ((dy.sub dj).add (wa.mul B))
    i := still_follow ((dc.sub de).add (wi.mul (two.sub ly)))
    o := still_follow ((dd.sub dj).add (wo.mul two)) }

/-! ## 5. The twelve head cells -/

/-- All twelve cells, computed from the site at the turn and one leaf cell. -/
def headTerms (z : Arith.Site (SJet (12+8))) (J : LogCell) : Terms 8 :=
  termsOf (headVec z (still (offsetCell-logTicks 7265 10000)) (still (logTicks 7265 10000))
    (restJet J))

/-- Uses only `K`, `t`, `shapes`, `fullA` and `fullQ` of the site: no anchor and no pivot guard. -/
theorem head_terms {z : Arith.Site (SJet (12+8))}
    (h : HeadRel (rel := Follow) z pointSite) {t : Ticks} (B : Bound offsetCell offset8)
    {J : LogCell} (hJ : Bound J (leafCharge t)) :
    TermFacts (headTerms z J) (tickHead t) := by
  have lx : Bound (logTicks 7265 10000) (Real.log chosen.x) :=
    log_bound (by norm_num [chosen]) (by decide +kernel)
  have v : VecRel Follow
      (headVec z (still (offsetCell-logTicks 7265 10000)) (still (logTicks 7265 10000))
        (restJet J))
      (rows fun x ↦ headSix offset8 (leafCharge t) (pin x)) := by
    rw [← head_point offset8 (leafCharge t)]
    exact (jetSound (12+8)).headRel h (still_follow (B.sub lx)) (still_follow lx)
      (rest_rel B hJ)
  rw [tickHead_six]
  exact termsBound (F := headSix offset8 (leafCharge t)) v

end
end Domino.Motif.Eight.Trajectory

/-! ## 6. The two fields for one packet -/

namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

variable {m : Menu}

/-- The field `head`. The leaf rate is read from the packet's own table. -/
def headCells (P : LawPacket m) (z : Arith.Site (SJet (12+8))) : Terms 8 :=
  headTerms z (logTicks (P.rates.rate false Eight.leaf 0) baseN)

/-- The field `headFacts`. -/
theorem head_facts (P : LawPacket m) (w : Banded P.rates) {N : Finset Forest}
    {z : Arith.Site (SJet (12+8))} (j : JetFacts N z) :
    TermFacts (headCells P z) (tickHead P.rates.rate) :=
  head_terms j.site.toHead (offset_bound P.binds) (leafBound (t := P.rates.rate) (P.leaf_band w))

end
end Domino.Motif.Bind
