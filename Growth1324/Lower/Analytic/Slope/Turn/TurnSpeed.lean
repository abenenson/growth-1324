module

public import Growth1324.Lower.Analytic.Turn.Graph.FrozenCrossing
public import Growth1324.Lower.Analytic.Crossing.Baseline

/-! # The signed vertical speed at the actual turn -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

open Spatial

theorem actualSmall : actual.point.1 < 1 := by
  obtain ⟨_,_,_,_,b,_⟩ := geometry
  exact actual.cert.band.2.trans_lt (b.trans_lt (by norm_num))

def speedCell : Compact.Cell 12 := EndpointDet.row12.gs / (-EndpointDet.row12.gz)

theorem speedRead :
    0 < (-EndpointDet.row12.gz).lo ∧
    speedCell = ⟨3513095112231,3513095113111,true⟩ ∧
    (EndpointDet.row12.gs / EndpointDet.row12.gz).ok = false := by
  decide +kernel

theorem actualGradient : Encloses actual.point EndpointDet.row12 := by
  have w := actual.cert.widePoint
  exact Readout.enclose (SourceBox.fits12 w) Readout.accepted12 (JetExpr.wideJet w)

/-- The time component is zero at this point. No cancellation of a nonzero clock term. -/
theorem actualRatio :
    actual.slope = part true G actual.point / (-part false G actual.point) := by
  have h := actual.facts.2.2.2.2.2.1
  have row := (null_rows (wide_rect actual.facts.2.1) h).2.2
  have p := actualGradient.gz.neg.mem.pos speedRead.1
  rw [eq_div_iff p.ne']
  simp only [one_mul,zero_mul,add_zero] at row
  rw [mul_neg]
  exact (eq_neg_of_add_eq_zero_left row).symm

theorem actualSpeed : Bound speedCell actual.slope := by
  rw [actualRatio]
  exact actualGradient.gs.div actualGradient.gz.neg speedRead.1

theorem actualStrict :
    3513095112231 / 10^12 < actual.slope ∧ actual.slope < 3513095113111 / 10^12 := by
  have p := actualGradient.gz.neg.mem.pos speedRead.1
  have s := actualGradient.gs.mem
  have z := actualGradient.gz.mem
  norm_num [Compact.Cell.Holds,Compact.scale,EndpointDet.row12] at s z
  rw [actualRatio,lt_div_iff₀ p,div_lt_iff₀ p]
  constructor <;> linarith only [s.1,s.2,z.1,z.2]

theorem actualBeta {m : Menu} (f : Frozen m) (hb : f.base = base8) :
    |beta8 f actual.point.2.1 + 332951998959401459 / 10^18| < 2/10^18 := by
  exact beta8_range f hb actual.cert.size.range

end
end Domino.Motif.Eight.Trajectory
