module

public import Growth1324.Lower.Analytic.Turn.Center.ChordMargins
public import Growth1324.Lower.Analytic.Turn.Center.CenterResiduals

/-! # Shifted exit checks and reduction of the path to one time bound -/
@[expose] public section
namespace Domino.Motif.Eight.ChordSigns
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

/-- The two original path corners, with their distinct times. -/
theorem pathSigns : 0 < G (left,tlo,zlo) ∧ G (finish,thi,zhi) < 0 := by
  have h : tlo ≤ thi := wideEnds.1.2.2.1
  exact ⟨lt_trans (by norm_num) (pathLow (Set.left_mem_Icc.mpr h)),
    lt_trans (pathHigh (Set.right_mem_Icc.mpr h)) (by norm_num)⟩

/-- Both shifted exit signs hold independently of the path hypotheses. -/
theorem exitChecks : ExitChecks8 := by
  have h : tlo ≤ thi := wideEnds.1.2.2.1
  exact ⟨lt_trans (by norm_num) (exitLow (Set.left_mem_Icc.mpr h)),
    lt_trans (exitHigh (Set.right_mem_Icc.mpr h)) (by norm_num)⟩

/-- At the actual upper time, the unshifted replacement would fail. -/
theorem rejectUnshifted : ¬ G (finish, thi, Station.center.2.2 + exitRad) < 0 := by
  have h : tlo ≤ thi := wideEnds.1.2.2.1
  exact not_lt.mpr (le_trans (by norm_num) (unshifted (Set.right_mem_Icc.mpr h)).le)

/-- Supply only the remaining uniform time derivative estimate. -/
theorem pathChecks (time : ∀ x ∈ wide, timeD G x < 40) : PathChecks8 := by
  obtain ⟨vertical, slope, narrow⟩ := JetExpr.domainChecks
  exact ⟨CenterJet.centerF, CenterJet.centerG, pathSigns.1, pathSigns.2,
    vertical, time, slope, narrow⟩

/-- The time estimate is exactly the remaining path condition. -/
theorem path_iff_time : PathChecks8 ↔ ∀ x ∈ wide, timeD G x < 40 := by
  exact ⟨PathChecks8.time, pathChecks⟩

end Domino.Motif.Eight.ChordSigns
