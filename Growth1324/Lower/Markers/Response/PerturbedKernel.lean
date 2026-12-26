module

public import Growth1324.Lower.Markers.Response.EmptyAndSingleton

/-! # Recover the perturbed kernel with the spatial rows fixed -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

set_option maxHeartbeats 600000

def flow (c a l b w n h j : ℝ) :=
  c + (a*(h*l)+h*((h*l)*(b+w*j)+n))

def flowD (a l b w n h j Q J : ℝ) :=
  let L := h*l
  let B := b+w*j
  h*(Q*(a*L+h*((L*B+L*B)+n))+L*w*J)

theorem flowSlope {f g : ℝ → ℝ} {h j Q J : ℝ}
    (hf : Jet f h (h*h*Q)) (hg : Jet g j J) (c a l b w n : ℝ) :
    HasDerivAt (fun r ↦ flow c a l b w n (f r) (g r)) (flowD a l b w n h j Q J) 0 := by
  have L := hf.mul (jet_const l)
  have B := (jet_const b).add (hg.scale w)
  have d := ((jet_const c).add ((L.scale a).add (hf.mul
    ((L.mul B).add (jet_const n))))).slope
  convert d using 1
  · rfl
  unfold flowD
  ring

def moveH (t v r : ℝ) := t/(1-t*moveQ t r-t*(chosen.x+t*Short.ze t)*v)
def baseH (t v : ℝ) := t/Short.D t v

theorem moveHJet {t v : ℝ} (hq : Jet (moveQ t) (Short.q t) (shiftQ t))
    (hd : 0 < Short.D t v) :
    Jet (moveH t v) (baseH t v) (baseH t v*baseH t v*shiftQ t) := by
  have den := ((jet_const 1).sub (hq.scale t)).sub (jet_const (t*(chosen.x+t*Short.ze t)*v))
  apply (jet_const t).ratio den hd.ne'
  · exact (div_mul_cancel₀ _ hd.ne').symm
  change 0 = _ * Short.D t v + _
  unfold baseH
  field_simp
  ring

def fixedPart (s t v f : ℝ) := 1+t*(v*f)-chosen.dl s t*(t*v)-chosen.H s t*v
def leafPart (t v l : ℝ) := v*(simpleDen t v + t*t*l)
def bandPart (s t v : ℝ) :=
  simpleDen t v*(chosen.y*chosen.dt s t+chosen.dll s t)+chosen.dll s t*(t*v*Short.zs t)
def tailPart (s t v m p : ℝ) := t*v*t*t*(chosen.y*chosen.dt s t*m+chosen.dll s t*p)

theorem expandFlow (s t v f l m p q j : ℝ) :
    let z := Short.ze t
    let L := solveA t v q z (t*v) (t*(t*l))
    let A := solveA t v q z (t*chosen.y*L) (t*(t*t*chosen.y*m))
    let B := solveA t v q z (t*L*j+t*L) (t*(L*(chosen.x*j+Short.zs t)+t*t*p))
    1+t*(v*f)+chosen.dl s t*(L-t*v)+chosen.dt s t*(A-t*chosen.y*L)+
      chosen.dll s t*(B-t*L)-chosen.H s t*v =
    flow (fixedPart s t v f) (t*chosen.leafExtra s) (leafPart t v l)
      (bandPart s t v) (chosen.dll s t) (tailPart s t v m p)
      (t/coupledDen t v q z) j := by
  dsimp only [solveA,flow,fixedPart,leafPart,bandPart,tailPart,Weights.dl]
  generalize coupledDen t v q (Short.ze t) = d
  unfold simpleDen
  ring

def pathLeg (s t v : ℝ) :=
  leafPart t v (Short.last t v (pureValue s t) (cutValue s t))
def pathTail (s t v : ℝ) :=
  tailPart s t v (Short.tree t v (pureValue s t) (cutValue s t))
    (Short.pair t v (pureValue s t) (cutValue s t))
def pathConst (s t v : ℝ) :=
  fixedPart s t v (simpleQ t v (lastSix s t).val (wholeSix s t).val)

theorem emptyTilt (s t v r : ℝ) (ht : 0 < t) :
    tilt ((s,t,v),unit6 0) (0,r) = flow (pathConst s t v) (t*chosen.leafExtra s)
      (pathLeg s t v) (bandPart s t v) (chosen.dll s t) (pathTail s t v)
      (moveH t v r) (moveJ t r) := by
  have rows := Short.sources t v s
  have b : (unpack (unit6 0)).scale t⁻¹ = ⟨t⁻¹,0,0,0,0,0⟩ := by
    change (unpack ((1,0,0),(0,0,0))).scale _ = _
    simp [unpack,Six.scale]
  have d : emptyShift t (u t) (lastSix s t) (wholeSix s t) ((unpack (unit6 0)).scale t⁻¹)
      = shiftU t := by
    rw [emptyShift,rows.den,b,shiftU]
    simp only [mul_inv_cancel₀ ht.ne',mul_one]
  dsimp only [tilt]
  rw [d,b]
  simp only [kick,add_zero,Weights.J,recovered,offset,Six.plus,Six.scale,mul_zero]
  rw [rows.emptyZ,rows.emptyC,rows.singleZ,rows.singleC,rows.l,rows.branch,
    add_assoc _ (v*(lastSix s t).ll) (wholeSix s t).ll,rows.ll]
  unfold moveH
  rw [← detForm]
  exact expandFlow s t v _ _ _ _ (moveQ t r) (moveJ t r)

def emptyRatio (x : Point) :=
  let s := S x
  let t := T x
  let v := Y x
  flowD (t*chosen.leafExtra s) (pathLeg s t v) (bandPart s t v)
    (chosen.dll s t) (pathTail s t v) (baseH t v) (Short.single t) (shiftQ t) (shiftJ t) /
      chosen.cs s t

open Filter Topology
/-- Near the actual point the empty-source ratio gives response coefficient 0. -/
theorem emptyGerm : emptyRatio =ᶠ[𝓝 actual.point] coefficient 0 := by
  filter_upwards [Short.region_open.mem_nhds actualFits.region] with x hx
  have h := Short.region_rect hx
  have lo : 0 < T x := lt_trans (by norm_num) hx.2.1.1
  have hi : T x ≤ 1/5 := le_trans hx.2.1.2.le (by norm_num)
  have sm : S x ≤ 1 := le_trans hx.1.2.le (by norm_num)
  obtain ⟨p,_,_,e,d⟩ := Short.pivots h
  have q := childQJet lo p e
  have j := flowSlope (moveHJet q d) (childJJet q e) (pathConst (S x) (T x) (Y x))
    (T x*chosen.leafExtra (S x)) (pathLeg (S x) (T x) (Y x)) (bandPart (S x) (T x) (Y x))
    (chosen.dll (S x) (T x)) (pathTail (S x) (T x) (Y x))
  have k := (tilt_diff sm lo hi (safe_rect.safe h) (unit6 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 (0:ℝ)).prodMk (hasDerivAt_id' (0:ℝ))) rfl
  have a := k.unique (j.congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ emptyTilt (S x) (T x) (Y x) r lo))
  rw [coefficient,responseMap,a]
  rfl

end
end Domino.Motif.Eight.Trajectory
