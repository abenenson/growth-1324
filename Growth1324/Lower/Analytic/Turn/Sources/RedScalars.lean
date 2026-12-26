module

public import Growth1324.Lower.Analytic.Turn.Sources.SquareRoot

/-! # Four red scalar enclosures from one radical -/
@[expose] public section
namespace Domino.Motif.Eight.SharedRed
open Station Spatial Filter Topology
set_option maxHeartbeats 500000

set_option maxRecDepth 2048

structure Values (p : ℕ) where
  u : Compact.Cell p
  k : Compact.Cell p
  du : Compact.Cell p
  dk : Compact.Cell p
  deriving DecidableEq

structure Covers {p : ℕ} (q : Values p) (t : ℝ) : Prop where
  valU : Bound q.u (u t)
  valK : Bound q.k (k t)
  slopeU : Bound q.du (Short.du t)
  slopeK : Bound q.dk (Short.dk t)

def denom : Fine := ⟨13199042023890180909552501841869,13199042023890180909552501841887,true⟩
def vBox : Fine := ⟨15152614836592026171372677966508,15152614836592026171372677966530,true⟩
def wBox : Fine := ⟨11949353744696070216258158867301,11949353744696070216258158867307,true⟩
def dvBox : Fine := ⟨50750210294232253627627092476163,50750210294232253627627092476392,true⟩

def fine : Values 31 :=
  ⟨⟨12680698186977500310950113919054,12680698186977500310950113919080,true⟩,
   ⟨1955393722604319416318859057339,1955393722604319416318859057346,true⟩,
   ⟨23860457214312873072841049704831,23860457214312873072841049705054,true⟩,
   ⟨17926627505747699410060738670412,17926627505747699410060738670478,true⟩⟩

theorem denomExact : upper+root = denom := by
  decide +kernel

theorem vExact : num2/denom = vBox := by
  decide +kernel

theorem wExact : num1+timeBox*xBox*vBox = wBox := by
  decide +kernel

def dUpper := -(num1+xBox+num2*timeBox*aBox+num3*tt*n)
def dLower := m+num2*timeBox*n₂
def dBeta := xBox*timeBox*(num2*lower+timeBox*dLower)

theorem dvExact : vBox*(dBeta*vBox-dUpper)/root = dvBox := by
  decide +kernel

def computed : Values 31 :=
  ⟨vBox/wBox,timeBox*lower*vBox,
    (dvBox-xBox*vBox*vBox)/(wBox*wBox),
    (lower+timeBox*dLower)*vBox+timeBox*lower*dvBox⟩

theorem resultExact : computed = fine := by
  decide +kernel

theorem positive : 0 < denom.lo ∧ 0 < root.lo ∧ 0 < wBox.lo ∧
    0 < (wBox*wBox).lo := by
  decide +kernel

theorem reject :
    (num2 / ({denom with lo := 0} : Fine)).ok = false ∧
    (vBox / ({wBox with ok := false} : Fine)).ok = false ∧
    vBox*(dBeta*vBox+dUpper)/root ≠ dvBox ∧
    (dvBox+xBox*vBox*vBox)/(wBox*wBox) ≠ fine.du ∧
    (lower+timeBox*dLower)*vBox ≠ fine.dk := by
  decide +kernel

variable {t : ℝ}

theorem vBound (a : Bound timeBox t) : Bound vBox (v t) := by
  have d := (upperBound a).add (rootBound a).2
  rw [denomExact] at d
  rw [← vExact]
  exact const2.div d positive.1

theorem wBound (a : Bound timeBox t) : Bound wBox (Short.w t) := by
  rw [← wExact]
  exact const1.add ((a.mul xBound).mul (vBound a))

theorem dLowerBound (a : Bound timeBox t) : Bound dLower (Short.dL t) := by
  exact mBound.add ((const2.mul a).mul n₂Bound)

theorem dvBound (a : Bound timeBox t) : Bound dvBox (Short.dv t) := by
  have b := vBound a
  have j : Bound dUpper (Short.dU t) :=
    (((const1.add xBound).add ((const2.mul a).mul aBound)).add
      ((const3.mul (a.mul a)).mul nBound)).neg
  have l : Bound dBeta (Short.dBeta t) :=
    (xBound.mul a).mul ((const2.mul (lowerBound a)).add (a.mul (dLowerBound a)))
  rw [← dvExact]
  exact (b.mul ((l.mul b).sub j)).div (rootBound a).2 positive.2.1

theorem fineBound (a : Bound timeBox t) : Covers fine t := by
  have b := vBound a
  have w := wBound a
  have l := lowerBound a
  have j := dvBound a
  rw [← resultExact]
  exact ⟨b.div w positive.2.2.1,(a.mul l).mul b,
    (j.sub ((xBound.mul b).mul b)).div (w.mul w) positive.2.2.2,
    ((l.add (a.mul (dLowerBound a))).mul b).add ((a.mul l).mul j)⟩

theorem Covers.actual {p : ℕ} {q : Values p} (h : Covers q t) (a : t ∈ times) :
    Bound q.u (u t) ∧ Bound q.k (k t) ∧ Bound q.du (deriv u t) ∧ Bound q.dk (deriv k t) := by
  rw [(Short.u_deriv a).deriv,(Short.k_deriv a).deriv]
  exact ⟨h.valU,h.valK,h.slopeU,h.slopeK⟩

theorem fineEnds : Covers fine tlo ∧ Covers fine thi := by
  exact ⟨fineBound timesCovered.1,fineBound timesCovered.2⟩

end Domino.Motif.Eight.SharedRed
