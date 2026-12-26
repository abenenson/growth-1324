module

public import Growth1324.Lower.Analytic.Turn.Sources.SourceCutDerivatives

/-! # Analytic time factors and literal source coefficients -/
@[expose] public section
namespace Domino.Motif.Eight.SourceBox
open Station Spatial Filter Topology
set_option maxHeartbeats 500000

variable {p : ℕ} {x : Point} {r : Site p} {a b : Compact.Cell p} {f g : ℝ → ℝ}

/-- Scalar calculations lift to full spatial jets because the functions
depend only on time throughout a neighborhood. -/
structure Timed (x : Point) (a : Compact.Cell p) (f : ℝ → ℝ) : Prop where
  an : AnalyticAt ℝ f (T x)
  val : Bound a (f (T x))

theorem Timed.lift (u : Timed x a f) :
    Spatial.Tracks x (flat a) (fun y ↦ f (T y)) := by
  exact Spatial.time u.an u.val

theorem Timed.fixed {v : ℝ} (h : Bound a v) : Timed x a (fun _ ↦ v) := by
  exact ⟨analyticAt_const,h⟩

theorem Timed.add (u : Timed x a f) (v : Timed x b g) :
    Timed x (a+b) (fun t ↦ f t+g t) := by
  exact ⟨u.an.add v.an,u.val.add v.val⟩

theorem Timed.sub (u : Timed x a f) (v : Timed x b g) :
    Timed x (a-b) (fun t ↦ f t-g t) := by
  exact ⟨u.an.sub v.an,u.val.sub v.val⟩

theorem Timed.mul (u : Timed x a f) (v : Timed x b g) :
    Timed x (a*b) (fun t ↦ f t*g t) := by
  exact ⟨u.an.mul v.an,u.val.mul v.val⟩

theorem Timed.div (u : Timed x a f) (v : Timed x b g) (d : 0 < b.lo) :
    Timed x (a/b) (fun t ↦ f t/g t) := by
  exact ⟨u.an.div v.an (v.val.mem.pos d).ne',u.val.div v.val d⟩

theorem Fits.clock (h : Fits r x) : Timed x r.t (fun t ↦ t) := by
  exact ⟨analyticAt_id,h.t⟩

theorem Fits.baseU (h : Fits r x) : Timed x r.red.u u := by
  exact ⟨(Short.redAnalytic (Short.region_rect h.region)).1,h.red.valU⟩

structure Factors (p : ℕ) where
  b0 : Compact.Cell p
  c0 : Compact.Cell p
  a1 : Compact.Cell p
  b1 : Compact.Cell p
  c1 : Compact.Cell p
  deriving DecidableEq

structure Rows (p : ℕ) where
  ze : Compact.Cell p
  ce : Compact.Cell p
  zs : Compact.Cell p
  cs : Compact.Cell p
  deriving DecidableEq

def factors (r : Site p) : Factors p :=
  let X := wt p 7265
  let gamma := X+wt p (-2104)+wt p 2490
  let c := X+wt p (-1581)+wt p 1805
  let d := X+wt p (-2104)+wt p 1063
  let t := r.t
  ⟨t*gamma*wt p 1805,t*wt p 1063,t*wt p (-1581)*gamma,
    t*t*gamma*wt p (-794)*c,t*t*wt p (-726)*d⟩

def rows (r : Site p) (b : Factors p) : Rows p :=
  let two := Compact.Cell.one + Compact.Cell.one (p := p)
  ⟨wt p (-2104)+b.a1+b.b1+b.c1,wt p 2490+b.b0+b.c0,
    r.t*(b.a1+two*(b.b1+b.c1)),r.t*(wt p 2490+two*(b.b0+b.c0))⟩

structure FactorFacts (x : Point) (b : Factors p) : Prop where
  b0 : Timed x b.b0 Short.b0
  c0 : Timed x b.c0 Short.c0
  a1 : Timed x b.a1 Short.a1
  b1 : Timed x b.b1 Short.b1
  c1 : Timed x b.c1 Short.c1

structure RowFacts (x : Point) (c : Rows p) : Prop where
  ze : Timed x c.ze Short.ze
  ce : Timed x c.ce Short.ce
  zs : Timed x c.zs Short.zs
  cs : Timed x c.cs Short.cs

theorem factorsSound (h : Fits r x) : FactorFacts x (factors r) := by
  have t := h.clock
  have xx := Timed.fixed (x := x) (xTracks (x := x) h.digits).val
  have j := Timed.fixed (x := x) (jTracks (x := x) h.digits).val
  have a := Timed.fixed (x := x) (aTracks (x := x) h.digits).val
  have e := Timed.fixed (x := x) (eTracks (x := x) h.digits).val
  have hh := Timed.fixed (x := x) (hTracks (x := x) h.digits).val
  have b := Timed.fixed (x := x) (bTracks (x := x) h.digits).val
  have i := Timed.fixed (x := x) (iTracks (x := x) h.digits).val
  have o := Timed.fixed (x := x) (oTracks (x := x) h.digits).val
  have gamma := (xx.add j).add a
  have c := (xx.add e).add i
  have d := (xx.add j).add o
  exact ⟨(t.mul gamma).mul i,t.mul o,(t.mul e).mul gamma,
    (((t.mul t).mul gamma).mul hh).mul c,((t.mul t).mul b).mul d⟩

theorem rowsSound {b : Factors p} (h : Fits r x) (v : FactorFacts x b) :
    RowFacts x (rows r b) := by
  have j := Timed.fixed (x := x) (jTracks (x := x) h.digits).val
  have a := Timed.fixed (x := x) (aTracks (x := x) h.digits).val
  have two := Timed.fixed (x := x) (twoTracks (x := x) (p := p)).val
  exact ⟨((j.add v.a1).add v.b1).add v.c1,(a.add v.b0).add v.c0,
    h.clock.mul (v.a1.add (two.mul (v.b1.add v.c1))),
    h.clock.mul (a.add (two.mul (v.b0.add v.c0)))⟩

def sourceValid (b : Factors p) (c : Rows p) :=
  good b.b0 && good b.c0 && good b.a1 && good b.b1 && good b.c1 &&
    good c.ze && good c.ce && good c.zs && good c.cs

def factors12 : Factors 12 :=
  ⟨⟨24454729434,24454729436,true⟩,
   ⟨18823514742,18823514743,true⟩,
   ⟨-21419904288,-21419904285,true⟩,
   ⟨-1426584310,-1426584308,true⟩,
   ⟨-1416906240,-1416906238,true⟩⟩
def rows12 : Rows 12 :=
  ⟨⟨-234663394838,-234663394831,true⟩,
   ⟨292278244176,292278244179,true⟩,
   ⟨-4800064504,-4800064501,true⟩,
   ⟨59420061199,59420061202,true⟩⟩

theorem factorsExact12 : factors row12 = factors12 := by
  decide +kernel

theorem rowsExact12 : rows row12 factors12 = rows12 := by
  decide +kernel

theorem sourcesAccepted12 : sourceValid factors12 rows12 = true := by
  decide +kernel

theorem sourcesRejected12 :
    rows row12 {factors12 with c1 := factors12.c0} ≠ rows12 ∧
    sourceValid factors12 {rows12 with zs := {rows12.zs with ok := false}} = false := by
  decide +kernel
/-- The 12-place factors and coefficient rows enclose their analytic time functions on `wide`. -/
theorem sources12 (h : x ∈ wide) : FactorFacts x factors12 ∧ RowFacts x rows12 := by
  have a := factorsSound (fits12 h)
  rw [factorsExact12] at a
  have b := rowsSound (fits12 h) a
  rw [rowsExact12] at b
  exact ⟨a,b⟩

def factors31 : Factors 31 :=
  ⟨⟨244547294348470716941841325773,244547294348470716941841325775,true⟩,
   ⟨188235147428757070199341949976,188235147428757070199341949977,true⟩,
   ⟨-214199042861458284479252706953,-214199042861458284479252706951,true⟩,
   ⟨-14265843090974750775490844340,-14265843090974750775490844338,true⟩,
   ⟨-14169062390976746715292550284,-14169062390976746715292550283,true⟩⟩
def rows31 : Rows 31 :=
  ⟨⟨-2346633948343409781970036101577,-2346633948343409781970036101572,true⟩,
   ⟨2922782441777227787141183275749,2922782441777227787141183275752,true⟩,
   ⟨-48000645026492079356416769878,-48000645026492079356416769876,true⟩,
   ⟨594200612006239883223532541827,594200612006239883223532541830,true⟩⟩

theorem factorsExact31 : factors row31 = factors31 := by
  decide +kernel

theorem rowsExact31 : rows row31 factors31 = rows31 := by
  decide +kernel

theorem sourcesAccepted31 : sourceValid factors31 rows31 = true := by
  decide +kernel

theorem sourcesRejected31 :
    rows row31 {factors31 with c1 := factors31.c0} ≠ rows31 ∧
    sourceValid factors31 {rows31 with zs := {rows31.zs with ok := false}} = false := by
  decide +kernel
/-- The 31-place factors and coefficient rows enclose their analytic time functions on `seed`. -/
theorem sources31 (h : x ∈ seed) : FactorFacts x factors31 ∧ RowFacts x rows31 := by
  have a := factorsSound (fits31 h)
  rw [factorsExact31] at a
  have b := rowsSound (fits31 h) a
  rw [rowsExact31] at b
  exact ⟨a,b⟩

end Domino.Motif.Eight.SourceBox
