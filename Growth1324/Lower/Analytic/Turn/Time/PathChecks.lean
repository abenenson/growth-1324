module

public import Growth1324.Lower.Analytic.Turn.Time.KernelDerivatives
public import Growth1324.Lower.Analytic.Turn.Center.PathReduction

/-! # The time bound and the full stationary path checks -/
@[expose] public section
namespace Domino.Motif.Eight.WideTime
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Spatial
variable {x : Point}

/-- The marker and free value are held fixed throughout this derivative. -/
theorem derivative (h : x ∈ wide) :
    timeD G x = timeD kernel8 x + S x * (1+S x) * timeD (part true kernel8) x := by
  have a := (original h).an
  have s : DifferentiableAt ℝ S x := ds.differentiableAt
  have b := s.mul (differentiableAt_const (1 : ℝ) |>.add s)
  have z : timeD S x = 0 := by
    rw [timeD, (show fderiv ℝ S x = ds from ds.hasFDerivAt.fderiv)]
    rfl
  have c : timeD (fun _ : Point ↦ (1:ℝ)) x = 0 := by simp [timeD]
  change timeD (fun y ↦ kernel8 y + S y * (1+S y) * part true kernel8 y) x = _
  erw [timeAdd a.differentiableAt (b.mul (diffPart a true)), timeMul b (diffPart a true),
    timeMul s ((differentiableAt_const _).add s), timeAdd (differentiableAt_const _) s]
  simp only [z, c, zero_add, zero_mul, mul_zero, Pi.mul_apply, Pi.add_apply]

def result : Cell := ⟨11335905857379, 11335905857956, true⟩
def factor := sBox.v*(Compact.Cell.one+sBox.v)

theorem exactResult : kernelB.t+factor*kernelB.m = result := by
  decide +kernel

/-- Read the time slot and both orders of the mixed derivative from the same jet. -/
theorem enclosure (h : x ∈ wide) :
    Bound result (timeD G x) ∧ Bound kernelB.m (timeD (part true kernel8) x) ∧
    Bound kernelB.m (part true (timeD kernel8) x) := by
  have k := original h
  have s := (coords h).1.val
  refine ⟨?_, k.mixed, k.reverse⟩
  rw [derivative h, ← exactResult]
  exact k.clock.add ((s.mul (oneBound.add s)).mul k.mixed)

theorem range (h : x ∈ wide) : 11 < timeD G x ∧ timeD G x < 12 := by
  have e := (enclosure h).1.mem
  norm_num [Compact.Cell.Holds, Compact.scale, result] at e
  constructor <;> linarith only [e.1, e.2]

/-- Omitting the mixed term or replacing it by a first partial changes the check. -/
theorem controls : kernelB.t.hi < 11 * 10^12 ∧
    (kernelB.t+factor*kernelB.s).hi < 11 * 10^12 ∧
    (kernelB.t+factor*kernelB.t).lo > 12 * 10^12 ∧
    (kernelB.t+factor*{kernelB.m with ok := false}).ok = false := by
  decide +kernel

theorem timeBound : ∀ x ∈ wide, timeD G x < 40 := by
  exact fun _ h ↦ (range h).2.trans (by norm_num)

/-- All eight checks without any stationary-path hypothesis. -/
theorem path : PathChecks8 := by
  exact ChordSigns.pathChecks timeBound

end Domino.Motif.Eight.WideTime
