module

public import Growth1324.Lower.Analytic.Turn.Sources.TimeFactors

/-! # Literal singleton solve and positive free and base divisors -/
@[expose] public section
namespace Domino.Motif.Eight.SourceBox
open Station Spatial Filter Topology
set_option maxHeartbeats 500000

set_option maxRecDepth 2048

structure Solve (p : ℕ) where
  pu : Compact.Cell p
  q : Compact.Cell p
  a : Compact.Cell p
  b : Compact.Cell p
  du : Compact.Cell p
  single : Compact.Cell p
  pz : J p
  dz : J p

variable {p : ℕ} {x : Point} {r : Site p} {c : Rows p} {s : Solve p}

def simpleBase (r : Site p) := Compact.Cell.one-r.t*wt p 7265*r.red.u
def simpleFree (r : Site p) := one-r.time*wtJ p 7265*r.free
def emptySolve (r : Site p) (c : Rows p) (pu : Compact.Cell p) :=
  (Compact.Cell.one+r.t*(r.red.u*c.ze+c.ce))/pu
def singleton (r : Site p) (c : Rows p) (s : Solve p) :=
  r.t*(s.a*(r.red.u*c.zs+c.cs)+r.t*r.red.u*(wt p 7265*s.q+c.ze))/s.du
def coupledFree (r : Site p) (s : Solve p) := flat s.a-flat s.b*r.free

/-- Check each operation on the proposed predecessor, including all six
entries wherever the free value varies. -/
def matchesRows (r : Site p) (c : Rows p) (s : Solve p) :=
  decide (simpleBase r = s.pu ∧ simpleFree r = s.pz ∧
    emptySolve r c s.pu = s.q ∧ Compact.Cell.one-r.t*s.q = s.a ∧
    r.t*(wt p 7265+r.t*c.ze) = s.b ∧ s.a-s.b*r.red.u = s.du ∧
    coupledFree r s = s.dz ∧ singleton r c s = s.single)

def allValid (s : Solve p) :=
  good s.pu && good s.q && good s.a && good s.b && good s.du && good s.single &&
    valid s.pz && valid s.dz

def guards (s : Solve p) :=
  decide (0 < s.pu.lo ∧ 0 < s.pz.v.lo ∧ 0 < s.a.lo ∧ 0 < s.du.lo ∧ 0 < s.dz.v.lo)

structure Solved (x : Point) (s : Solve p) : Prop where
  positive : 0 < s.pu.lo ∧ 0 < s.pz.v.lo ∧ 0 < s.a.lo ∧ 0 < s.du.lo ∧ 0 < s.dz.v.lo
  pu : Timed x s.pu (fun t ↦ Short.P t (u t))
  q : Timed x s.q Short.q
  a : Timed x s.a (fun t ↦ 1-t*Short.q t)
  b : Timed x s.b (fun t ↦ t*(chosen.x+t*Short.ze t))
  du : Timed x s.du (fun t ↦ Short.D t (u t))
  single : Timed x s.single Short.single
  pz : Spatial.Tracks x s.pz (fun y ↦ Short.P (T y) (Y y))
  dz : Spatial.Tracks x s.dz (fun y ↦ Short.D (T y) (Y y))

theorem solveSound (h : Fits r x) (v : RowFacts x c) (e : matchesRows r c s = true)
    (d : guards s = true) : Solved x s := by
  unfold matchesRows at e
  obtain ⟨ep,ez,eq,ea,eb,ed,ey,ej⟩ := of_decide_eq_true e
  unfold guards at d
  have pos := of_decide_eq_true d
  have t := h.clock
  have z := Spatial.free h.z
  have u0 := h.baseU
  have X := Timed.fixed (x := x) (xTracks (x := x) h.digits).val
  have I := Timed.fixed (x := x) (oneBound (p := p))
  have hp : Timed x s.pu (fun t ↦ Short.P t (u t)) := by
    rw [← ep]
    exact I.sub ((t.mul X).mul u0)
  have hq : Timed x s.q Short.q := by
    rw [← eq]
    exact (I.add (t.mul ((u0.mul v.ze).add v.ce))).div hp pos.1
  have ha : Timed x s.a (fun t ↦ 1-t*Short.q t) := by
    rw [← ea]
    exact I.sub (t.mul hq)
  have hb : Timed x s.b (fun t ↦ t*(chosen.x+t*Short.ze t)) := by
    rw [← eb]
    exact t.mul (X.add (t.mul v.ze))
  have hd : Timed x s.du (fun t ↦ Short.D t (u t)) := by
    rw [← ed]
    exact ha.sub (hb.mul u0)
  refine ⟨pos,hp,hq,ha,hb,hd,?_,?_,?_⟩
  · rw [← ej]
    exact (t.mul ((ha.mul ((u0.mul v.zs).add v.cs)).add
      ((t.mul u0).mul ((X.mul hq).add v.ze)))).div hd pos.2.2.2.1
  · rw [← ez]
    exact oneTracks.sub ((t.lift.mul X.lift).mul z)
  rw [← ey]
  exact ha.lift.sub (hb.lift.mul z)

def solve12 : Solve 12 :=
  ⟨⟨836865341307,836865341314,true⟩,
   ⟨1193815740001,1193815740018,true⟩,
   ⟨788600111170,788600111175,true⟩,
   ⟨121289663095,121289663097,true⟩,
   ⟨634796350075,634796350086,true⟩,
   ⟨51360492382,51360492392,true⟩,
   ⟨⟨672274270737,672274270743,true⟩,O,
    ⟨-128648009980,-128648009978,true⟩,O,O,O⟩,
   ⟨⟨479619480248,479619480259,true⟩,O,
    ⟨-121289663097,-121289663095,true⟩,O,O,O⟩⟩

theorem solveExact12 : matchesRows row12 rows12 solve12 = true := by
  decide +kernel

theorem solveAccepted12 : allValid solve12 = true ∧ guards solve12 = true := by
  decide +kernel

theorem solveRejected12 :
    guards {solve12 with du := {solve12.du with lo := 0}} = false ∧
    allValid {solve12 with q := {solve12.q with ok := false}} = false ∧
    matchesRows row12 rows12 {solve12 with single := solve12.q} = false ∧
    matchesRows row12 rows12 {solve12 with dz := {solve12.dz with z := O}} = false := by
  decide +kernel
/-- On `wide`, the 12-place solve tracks the singleton and certifies positive divisor bounds. -/
theorem solved12 (h : x ∈ wide) : Solved x solve12 := by
  exact solveSound (fits12 h) (sources12 h).2 solveExact12 solveAccepted12.2

def solve31 : Solve 31 :=
  ⟨⟨8368653413109202670278525648415,8368653413109202670278525648421,true⟩,
   ⟨11938157400083627002645668295841,11938157400083627002645668295855,true⟩,
   ⟨7886001111728646536618413918657,7886001111728646536618413918662,true⟩,
   ⟨1212896630960166755031372473308,1212896630960166755031372473310,true⟩,
   ⟨6347963500807876052348639931900,6347963500807876052348639931911,true⟩,
   ⟨513604923864593722595015442710,513604923864593722595015442718,true⟩,
   ⟨⟨6722742707417181971386958754666,6722742707417181971386958754670,true⟩,O,
    ⟨-1286480099783556081842162997721,-1286480099783556081842162997720,true⟩,O,O,O⟩,
   ⟨⟨4796194802534973609426745211629,4796194802534973609426745211640,true⟩,O,
    ⟨-1212896630960166755031372473310,-1212896630960166755031372473308,true⟩,O,O,O⟩⟩

theorem solveExact31 : matchesRows row31 rows31 solve31 = true := by
  decide +kernel

theorem solveAccepted31 : allValid solve31 = true ∧ guards solve31 = true := by
  decide +kernel

theorem solveRejected31 :
    guards {solve31 with du := {solve31.du with lo := 0}} = false ∧
    allValid {solve31 with q := {solve31.q with ok := false}} = false ∧
    matchesRows row31 rows31 {solve31 with single := solve31.q} = false ∧
    matchesRows row31 rows31 {solve31 with dz := {solve31.dz with z := O}} = false := by
  decide +kernel
/-- On `seed`, the 31-place solve tracks the singleton and certifies positive divisor bounds. -/
theorem solved31 (h : x ∈ seed) : Solved x solve31 := by
  exact solveSound (fits31 h) (sources31 h).2 solveExact31 solveAccepted31.2

end Domino.Motif.Eight.SourceBox
