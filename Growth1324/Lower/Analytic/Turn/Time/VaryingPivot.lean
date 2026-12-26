module

public import Growth1324.Lower.Analytic.Turn.Time.TimeInputs

/-! # The varying radical pivot on the wide box -/
@[expose] public section
namespace Domino.Motif.Eight.WideTime
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Spatial Filter Topology
variable {x : Point}

def yB := xW+jW+aW
def cB := xW+eW+iW
def dB := xW+jW+oW
def ellB := unitBox+jW/xW
def mB := aW+eW*yB/xW
def nB := iW*yB+oW
def n₂B := nB+(hW*cB*yB+bW*dB)/xW

theorem xPos : 0 < xW.v.lo := by
  decide +kernel

theorem yC : Cert x yB (fun _ ↦ chosen.y) := by
  exact (xC.add jC).add aC

theorem cC : Cert x cB (fun _ ↦ chosen.c) := by
  exact (xC.add eC).add iC

theorem dC : Cert x dB (fun _ ↦ chosen.d) := by
  exact (xC.add jC).add oC

theorem ellC : Cert x ellB (fun _ ↦ chosen.ell) := by
  exact unitC.add (jC.div xC xPos)

theorem mC : Cert x mB (fun _ ↦ chosen.m) := by
  exact aC.add ((eC.mul yC).div xC xPos)

theorem nC : Cert x nB (fun _ ↦ Short.n) := by
  exact (iC.mul yC).add oC

theorem n₂C : Cert x n₂B (fun _ ↦ Short.n₂) := by
  exact nC.add ((((hC.mul cC).mul yC).add (bC.mul dC)).div xC xPos)

def lowerB : Box :=
  ⟨⟨728751024967, 728751024970, true⟩,
   .zero,
   ⟨124850660980, 124850660983, true⟩,
   .zero⟩

theorem lowerBExact : ellB+tBox*mB+tBox*tBox*n₂B = lowerB := by
  decide +kernel

def upperB : Box :=
  ⟨⟨685107852306, 685107852309, true⟩,
   .zero,
   ⟨-1837676447264, -1837676447260, true⟩,
   .zero⟩

theorem upperBExact : unitBox-tBox*(unitBox+xW+tBox*aW+tBox*tBox*nB) = upperB := by
  decide +kernel

def rhoB : Box :=
  ⟨⟨634796350074, 634796350087, true⟩,
   .zero,
   ⟨-2583040146030, -2583040145978, true⟩,
   .zero⟩

theorem rhoBExact : upperB-twoW*(tBox*tBox*xW*lowerB)*vB = rhoB := by
  decide +kernel

theorem lowerC (h : x ∈ wide) : Cert x lowerB (fun y ↦ chosen.L (T y)) := by
  have t := (coords h).2.1
  rw [← lowerBExact]
  apply ((ellC.add (t.mul mC)).add ((t.mul t).mul n₂C)).transfer
  exact Eventually.of_forall fun y ↦ by simp only [Weights.L, sq]; rfl

theorem upperC (h : x ∈ wide) : Cert x upperB (fun y ↦ chosen.U (T y)) := by
  have t := (coords h).2.1
  rw [← upperBExact]
  apply (unitC.sub (t.mul (((unitC.add xC).add (t.mul aC)).add ((t.mul t).mul nC)))).transfer
  exact Eventually.of_forall fun y ↦ by simp only [Weights.U, sq]; rfl

/-- Transfer the positive-pivot identity on the whole open region before differentiating. -/
theorem rhoC (h : x ∈ wide) : Cert x rhoB (fun y ↦ Short.rho (T y)) := by
  have t := (coords h).2.1
  have b := ((t.mul t).mul xC).mul (lowerC h)
  rw [← rhoBExact]
  apply ((upperC h).sub ((twoC.mul b).mul (redInputs h).1)).transfer
  filter_upwards [Short.region_open.mem_nhds (Short.wide_region h)] with y hy
  have e := Short.pivot (time_mem (Short.region_rect hy))
  rw [beta, sq] at e
  exact e

end Domino.Motif.Eight.WideTime
