module

public import Growth1324.Lower.Analytic.Turn.Leaf.DividedTop

/-! # Downstream assembly with one shared leaf -/
@[expose] public section
namespace Domino.Motif.Eight.LeafTop
open Station SourceBox Spatial
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

variable {p : ℕ} {x : Point} {r : Site p} {d : Solve p} {v : Prior p}
  {c : SourceBox.Rows p} {a : Rates p} {b : Base p} {q : J p}

def front (d : Solve p) (c : SourceBox.Rows p) (a : Rates p) (b : Base p) :=
  b.leaf*(d.pz*(flat a.y*a.u+a.w)+a.w*(flat d.single+b.cross*flat c.zs))

def back (r : Site p) (v : Prior p) (a : Rates p) (b : Base p) :=
  b.cross*r.time*r.time*(flat a.y*a.u*v.tree+a.w*v.pair)

def crown (r : Site p) (d : Solve p) (c : SourceBox.Rows p) (v : Prior p)
    (a : Rates p) (b : Base p) :=
  front d c a b + back r v a b

noncomputable def realTop (x : Point) :=
  Short.top (S x) (T x) (Y x) (pureValue (S x) (T x)) (Short.redCut (S x) (T x))

theorem crownSound (hr : Fits r x) (hd : Solved x d) (hc : RowFacts x c)
    (hv : PriorFacts x v) (ha : RateFacts x a) (hb : BaseFacts x b) :
    Spatial.Tracks x (crown r d c v a b) realTop := by
  have t := hr.clock.lift
  have yu := (Spatial.fixed (x := x) ha.y).mul ha.u
  have j := hd.single.lift.add (hb.cross.mul hc.zs.lift)
  have B := (hd.pz.mul (yu.add ha.w)).add (ha.w.mul j)
  have N := ((hb.cross.mul t).mul t).mul ((yu.mul hv.tree).add (ha.w.mul hv.pair))
  exact (hb.leaf.mul B).add N

def finishJet (r : Site p) (d : Solve p) (a : Rates p) (b : Base p) (q : J p) :=
  let t := r.time
  let s := r.marker
  let A := t*(wtJ p 2490+s*flat a.m)
  let H := one-t*(one+flat a.ell*s)
  one+b.cross*b.freeQ+A*b.leaf+t*q/d.dz-H*r.free

theorem finishSound (hr : Fits r x) (hd : Solved x d) (ha : RateFacts x a)
    (hb : BaseFacts x b) (hq : Spatial.Tracks x q realTop) :
    Spatial.Tracks x (finishJet r d a b q) Short.explicitK := by
  have t := hr.clock.lift
  have s := Spatial.marker hr.s
  have A := t.mul ((aTracks (x := x) hr.digits).add (s.mul (Spatial.fixed ha.m)))
  have H := oneTracks.sub (t.mul (oneTracks.add ((Spatial.fixed ha.ell).mul s)))
  have U := (t.mul hq).div hd.dz hd.positive.2.2.2.2
  exact (((oneTracks.add (hb.cross.mul hb.freeQ)).add (A.mul hb.leaf)).add U).sub
    (H.mul (Spatial.free hr.z))

def assemble (r : Site p) (d : Solve p) (c : SourceBox.Rows p) (v : Prior p) :=
  let a := rates r
  let b := base r d v
  finishJet r d a b (crown r d c v a b)

theorem assembleSound (hr : Fits r x) (hd : Solved x d) (hc : RowFacts x c)
    (hv : PriorFacts x v) :
    Spatial.Tracks x (assemble r d c v) Short.explicitK := by
  have a := ratesSound hr
  have b := baseSound hr hd hv
  exact finishSound hr hd a b (crownSound hr hd hc hv a b)

end Domino.Motif.Eight.LeafTop
