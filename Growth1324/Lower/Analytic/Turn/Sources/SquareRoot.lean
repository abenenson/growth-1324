module

public import Growth1324.Lower.Analytic.Turn.Sources.Discriminant

/-! # The shared discriminant and positive square root -/
@[expose] public section
namespace Domino.Motif.Eight.SharedRed
open Station Spatial Filter Topology
set_option maxHeartbeats 500000

set_option maxRecDepth 2048

def gamma := xBox+jBox+aBox
def cBox := xBox+eBox+iBox
def dBox := xBox+jBox+oBox
def ell := num1+jBox/xBox
def m := aBox+eBox*gamma/xBox
def n := iBox*gamma+oBox
def n₂ := n+(hBox*cBox*gamma+bBox*dBox)/xBox
def tt := timeBox*timeBox
def lower := ell+timeBox*m+tt*n₂
def upper := num1-timeBox*(num1+xBox+timeBox*aBox+tt*n)
def betaBox := tt*xBox*lower
def delta := upper*upper-num4*betaBox
def discriminant : Fine := ⟨4029664060758898538631917484063,4029664060758898538631917484081,true⟩

theorem positiveX : 0 < xBox.lo := by
  decide +kernel

theorem gammaBound : Bound gamma chosen.y := by
  exact (xBound.add jBound).add aBound

theorem mBound : Bound m chosen.m := by
  exact aBound.add ((eBound.mul gammaBound).div xBound positiveX)

theorem nBound : Bound n Short.n := by
  exact (iBound.mul gammaBound).add oBound

theorem n₂Bound : Bound n₂ Short.n₂ := by
  have c := (xBound.add eBound).add iBound
  have d := (xBound.add jBound).add oBound
  exact nBound.add ((((hBound.mul c).mul gammaBound).add (bBound.mul d)).div xBound positiveX)

variable {t : ℝ}

theorem lowerBound (a : Bound timeBox t) : Bound lower (chosen.L t) := by
  have e := const1.add (jBound.div xBound positiveX)
  rw [Weights.L,sq]
  exact (e.add (a.mul mBound)).add ((a.mul a).mul n₂Bound)

theorem upperBound (a : Bound timeBox t) : Bound upper (chosen.U t) := by
  rw [Weights.U,sq]
  exact const1.sub (a.mul (((const1.add xBound).add (a.mul aBound)).add ((a.mul a).mul nBound)))

theorem deltaBound (a : Bound timeBox t) : Bound delta (disc t) := by
  rw [discOrder]
  have b := ((a.mul a).mul xBound).mul (lowerBound a)
  exact ((upperBound a).mul (upperBound a)).sub (const4.mul b)

theorem deltaExact : delta = discriminant := by
  decide +kernel

/-- Premature multiplication by four changes the actual discriminant cell. -/
theorem rejectOrder : upper*upper-num4*tt*xBox*lower ≠ discriminant := by
  decide +kernel

def rootLo : ℤ := 6347963500807876052348639931898
def rootHi : ℤ := 6347963500807876052348639931913
def root : Fine := ⟨6347963500807876052348639931898,6347963500807876052348639931913,true⟩

theorem rootExact : discriminant.radical rootLo rootHi = root := by
  decide +kernel

theorem rejectRoot :
    (discriminant.radical (rootLo+1) rootHi).ok = false ∧
    (discriminant.radical rootLo (rootHi-1)).ok = false ∧
    (discriminant.radical (-rootHi) (-rootLo)).ok = false ∧
    (({discriminant with ok := false} : Fine).radical rootLo rootHi).ok = false := by
  decide +kernel

theorem rootBound (a : Bound timeBox t) : 0 < disc t ∧ Bound root (Short.rho t) := by
  have b := deltaBound a
  rw [deltaExact] at b
  have v : (discriminant.radical rootLo rootHi).ok = true := by rw [rootExact]; rfl
  obtain ⟨pos,h⟩ := b.mem.radical v
  rw [rootExact] at h
  exact ⟨pos,rfl,h⟩

end Domino.Motif.Eight.SharedRed
