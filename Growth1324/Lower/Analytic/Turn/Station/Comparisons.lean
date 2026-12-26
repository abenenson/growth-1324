module

public import Growth1324.Lower.Analytic.Crossing.FirstTurn
public import Growth1324.Lower.Analytic.Crossing.MarkerWindows

/-! # Independent stationary comparisons and shifted exit geometry -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section

/-- First stationary residual. -/
def F := firstEq kernel8
/-- Second stationary residual. -/
def G := secondEq kernel8
/-- Partial derivative at fixed size in one of the two ordered directions. -/
def part (i : Bool) (f : Point → ℝ) (x : Point) :=
  fderiv ℝ f x (if i then (1,0,0) else (0,0,1))
/-- Size partial. -/
def timeD (f : Point → ℝ) (x : Point) := fderiv ℝ f x (0,1,0)
/-- Reduced derivative after imposing the second equation. -/
def M (x : Point) :=
  part true F x - part false F x * part true G x / part false G x

/-- Center of the crossing. -/
def center : Point := (487488133223815011632123988959014409018290 / 10^42,
  177079160328087554279719614276795917429311 / 10^42,
  2547460542245620721011674761190021122906229 / 10^42)
/-- Left edge. -/
def left := center.1 - 1/10^27
/-- Right edge of the crossing. -/
def right := center.1 + 1/10^27
/-- Far edge of the exit. -/
def finish := center.1 + 7/(5*10^27)
/-- Lower time. -/
def tlo := center.2.1 - 1/10^35
/-- Upper time. -/
def thi := center.2.1 + 1/10^35
/-- Lower value. -/
def zlo := center.2.2 - 11/(2*10^27)
/-- Upper value. -/
def zhi := center.2.2 + 11/(2*10^27)
/-- Closed rectangle used for positivity. -/
def rect : Set Point := Icc (0,0,1) (1/2,9/50,13/5)
/-- Whole continuation domain. -/
def domain : Set Point := Icc (0,0,1) (finish,thi,zhi)
/-- Terminal comparison domain. -/
def wide : Set Point := Icc (left,tlo,zlo) (finish,thi,zhi)
/-- Narrow seed at the central marker only. -/
def seed : Set Point :=
  Icc (center.1,tlo,center.2.2-1/10^32) (center.1,thi,center.2.2+1/10^32)

/-- Each row is required independently. -/
structure PathChecks8 : Prop where
  centerF : |F center| ≤ 1/10^37
  centerG : |G center| ≤ 1/10^37
  low : 0 < G (left,tlo,zlo)
  high : G (finish,thi,zhi) < 0
  vertical : ∀ x ∈ wide, part false G x < -1/20
  time : ∀ x ∈ wide, timeD G x < 40
  slope : ∀ x ∈ wide, |M x| < 1/10^10
  narrow : ∀ x ∈ seed, |M x| < 1/10^29

/-- Divisor comparisons needed by the turn, separately from pivot guards. -/
structure BlockChecks8 : Prop where
  cut : ∀ x ∈ wide, 0 < (frozenBlock (some 0) x).divisor x.1
  full : ∀ x ∈ wide, 0 < (frozenBlock none x).divisor x.1

/-- Shifted center, independent of the crossing center. -/
def exitMid : ℝ := 2547460542245620721011674765405735258032119 / 10^42
/-- Exit half width. -/
def exitRad : ℝ := 1102719022520982 / 10^42
/-- Optional exit comparisons use two new corners. -/
structure ExitChecks8 : Prop where
  low : 0 < G (right,tlo,exitMid-exitRad)
  high : G (finish,thi,exitMid+exitRad) < 0

/-- Reject a substitution of the unshifted center. -/
theorem shifted : center.2.2 < exitMid-exitRad ∧ exitMid+exitRad < zhi := by
  norm_num [exitMid,exitRad,zhi,center]

/-- Strict and weak boundaries required for the continuation. -/
theorem geometry :
    2/5 ≤ left ∧ left < center.1 ∧ center.1 < right ∧ right < finish ∧ finish ≤ 1/2 ∧
    0 < tlo ∧ tlo < thi ∧ thi ≤ 9/50 ∧ 1 < zlo ∧ zlo < zhi ∧ zhi ≤ 13/5 := by
  norm_num [left,right,finish,tlo,thi,zlo,zhi,center]

/-- Align the time coordinate with the actual turn consumer. -/
theorem window_size {t : ℝ} (ht : t ∈ Icc tlo thi) : crossingSize t := by
  obtain ⟨a,b⟩ := ht
  norm_num [tlo,thi,center] at a b
  rw [crossingSize,abs_le]
  constructor <;> linarith only [a,b]

/-- With `PathChecks8` and monotonicity on `rect`, the high-corner bound extends to `domain`. -/
theorem vertical_bound (h : PathChecks8) (mono : MonotoneOn (part false G) rect)
    {x : Point} (hx : x ∈ domain) : part false G x < -1/20 := by
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l⟩ := geometry
  have top : (finish,thi,zhi) ∈ rect :=
    ⟨⟨by linarith, f.le.trans g.le, j.le.trans k.le⟩,e,i,l⟩
  have hw : (finish,thi,zhi) ∈ wide :=
    right_mem_Icc.mpr ⟨(b.trans (c.trans d)).le,g.le,k.le⟩
  exact (mono ⟨hx.1,hx.2.trans top.2⟩ top hx.2).trans_lt (h.vertical _ hw)

end
end Domino.Motif.Eight.Station
