module

public import Growth1324.Lower.Analytic.Turn.Sources.CornerInputs

/-! # Checked spatial jets of the pure and marked cuts -/
@[expose] public section
namespace Domino.Motif.Eight.SourceBox
open Station Spatial Filter Topology
set_option maxHeartbeats 500000

set_option maxRecDepth 2048
variable {p : ℕ} {x : Point} {r : Site p}

def good (a : Compact.Cell p) := a.ok && decide (a.lo ≤ a.hi)
def valid (a : J p) :=
  good a.v && good a.s && good a.z && good a.ss && good a.sz && good a.zz

def gap (r : Site p) := one - flat r.red.k*r.marker
def pureRow (r : Site p) (g : J p) := flat r.red.u/g
def cutRow (r : Site p) (g : J p) :=
  let t := r.time
  let b := flat r.red.u
  (b+t*flat r.red.du+t*b*flat r.red.dk*r.marker/g)/g

structure CutFacts (x : Point) (g R W : J p) : Prop where
  positive : 0 < g.v.lo
  gap : Spatial.Tracks x g (fun y ↦ 1-k (T y)*S y)
  pure : Spatial.Tracks x R (fun y ↦ pureValue (S y) (T y))
  marked : Spatial.Tracks x W (fun y ↦ Short.redCut (S y) (T y))

theorem CutFacts.original {g R W : J p} (h : CutFacts x g R W) (hx : x ∈ Short.region) :
    Spatial.Tracks x W (fun y ↦ cutValue (S y) (T y)) := by
  apply h.marked.transfer
  filter_upwards [Short.region_open.mem_nhds hx] with y hy
  exact (Short.redCut_eq (Short.region_rect hy)).symm

theorem soundCut {g R W : J p} (h : Fits r x)
    (e : gap r = g) (d : 0 < g.v.lo) (a : pureRow r g = R) (b : cutRow r g = W) :
    CutFacts x g R W := by
  have ht := Short.redAnalytic (Short.region_rect h.region)
  have hd := Short.scalarAnalytic h.region
  have u0 := Spatial.time (x := x) ht.1 h.red.valU
  have k0 := Spatial.time (x := x) ht.2.1 h.red.valK
  have du := Spatial.time (x := x) hd.2.1 h.red.slopeU
  have dk := Spatial.time (x := x) hd.2.2 h.red.slopeK
  have s := Spatial.marker h.s
  have t := Spatial.size h.t
  have hg : Spatial.Tracks x g (fun y ↦ 1-k (T y)*S y) := by
    rw [← e]
    exact oneTracks.sub (k0.mul s)
  rw [← a,← b]
  exact ⟨d,hg,u0.div hg d,((u0.add (t.mul du)).add
    ((((t.mul u0).mul dk).mul s).div hg d)).div hg d⟩

def gap12 : J 12 := ⟨⟨904676876442,904676876447,true⟩,⟨-195539372265,-195539372258,true⟩,O,O,O,O⟩
def pure12 : J 12 :=
  ⟨⟨1401682580486,1401682580524,true⟩,
   ⟨302963565255,302963565278,true⟩,O,
   ⟨130966772577,130966772594,true⟩,O,O⟩
def cut12 : J 12 :=
  ⟨⟨2108486400296,2108486400406,true⟩,
   ⟨999395813080,999395813171,true⟩,O,
   ⟨667041474776,667041474870,true⟩,O,O⟩

theorem gapExact12 : gap row12 = gap12 := by
  decide +kernel

theorem pureExact12 : pureRow row12 gap12 = pure12 := by
  decide +kernel

theorem cutExact12 : cutRow row12 gap12 = cut12 := by
  decide +kernel

theorem cutAccepted12 : 0 < gap12.v.lo ∧ valid gap12 = true ∧
    valid pure12 = true ∧ valid cut12 = true := by
  decide +kernel

theorem cutRejected12 :
    cut12.ss ≠ O ∧ cut12.s ≠ pure12.s ∧
    (pureRow row12 {gap12 with v := {gap12.v with lo := 0}}).v.ok = false ∧
    valid {cut12 with sz := {cut12.sz with ok := false}} = false := by
  decide +kernel
/-- On `wide`, the 12-place jets track the gap and both cuts, with positive lower bound for the gap. -/
theorem cuts12 (h : x ∈ wide) : CutFacts x gap12 pure12 cut12 := by
  exact soundCut (fits12 h) gapExact12 cutAccepted12.1 pureExact12 cutExact12

def gap31 : J 31 := ⟨⟨9046768764450053961233001686715,9046768764450053961233001686719,true⟩,⟨-1955393722604319416318859057346,-1955393722604319416318859057339,true⟩,O,O,O,O⟩
def pure31 : J 31 :=
  ⟨⟨14016825805040182314980395062134,14016825805040182314980395062170,true⟩,
   ⟨3029635652645084995899365169954,3029635652645084995899365169976,true⟩,O,
   ⟨1309667725838146330330381480803,1309667725838146330330381480822,true⟩,O,O⟩
def cut31 : J 31 :=
  ⟨⟨21084864003458049385377763523690,21084864003458049385377763523799,true⟩,
   ⟨9993958131165362342483303286587,9993958131165362342483303286679,true⟩,O,
   ⟨6670414748127047601090563872506,6670414748127047601090563872601,true⟩,O,O⟩

theorem gapExact31 : gap row31 = gap31 := by
  decide +kernel

theorem pureExact31 : pureRow row31 gap31 = pure31 := by
  decide +kernel

theorem cutExact31 : cutRow row31 gap31 = cut31 := by
  decide +kernel

theorem cutAccepted31 : 0 < gap31.v.lo ∧ valid gap31 = true ∧
    valid pure31 = true ∧ valid cut31 = true := by
  decide +kernel

theorem cutRejected31 :
    cut31.ss ≠ O ∧ cut31.s ≠ pure31.s ∧
    (pureRow row31 {gap31 with v := {gap31.v with lo := 0}}).v.ok = false ∧
    valid {cut31 with sz := {cut31.sz with ok := false}} = false := by
  decide +kernel
/-- On `seed`, the 31-place jets track the gap and both cuts, with positive lower bound for the gap. -/
theorem cuts31 (h : x ∈ seed) : CutFacts x gap31 pure31 cut31 := by
  exact soundCut (fits31 h) gapExact31 cutAccepted31.1 pureExact31 cutExact31

end Domino.Motif.Eight.SourceBox
