module

public import Growth1324.Lower.Analytic.Turn.Graph.CenterFibers

/-! # Top and lower tests on the actual residual graph -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Set Filter Topology
noncomputable section

variable {s t : ℝ}

theorem topTime : 0 < tlo ∧ tlo < thi ∧ 1/10 < tlo*chosen.ell ∧ 1/10 < thi*chosen.ell := by
  have a : 1/6 < tlo := by norm_num [tlo,Station.center]
  have b := geometry.2.2.2.2.2.2.1
  have e : 1/10 < tlo*chosen.ell :=
    lt_of_lt_of_le (by norm_num) (mul_le_mul a.le ell_lower.le (by norm_num)
      (lt_trans (by norm_num) a).le)
  exact ⟨lt_trans (by norm_num) a,b,e,e.trans
    (mul_lt_mul_of_pos_right b (lt_trans (by norm_num) ell_lower))⟩

theorem baseTop (h : s ∈ Icc 0 finish) : (s,thi) ∈ base := by
  exact ⟨⟨h.1,(topTime.1.trans topTime.2.1).le⟩,h.2,le_rfl⟩

theorem bandBase (h : s ∈ Icc left finish) (k : t ∈ Icc tlo thi) : (s,t) ∈ base := by
  exact ⟨⟨le_trans (by norm_num) (geometry.1.trans h.1),topTime.1.le.trans k.1⟩,h.2,k.2⟩

theorem bandLift (h : s ∈ Icc left finish) (k : t ∈ Icc tlo thi) : lift s t ∈ wide := by
  have a := bandBase h k
  have b := (liftMem a).2.2.2
  have l : zlo < height (left,tlo) :=
    lowHeight (wide_in_domain wideEnds.1) WideTime.path.low
  have le := graph.mono (project (wide_in_domain wideEnds.1)) a ⟨h.1,k.1⟩
  exact ⟨⟨h.1,k.1,l.le.trans le⟩,h.2,k.2,b⟩

/-- A uniform quadratic lower bound controls even markers far from the seed. -/
theorem cushion {m d c : ℝ} (h : |m| < 1/10^29) (a : 1/10 < c) :
    0 < 6/10^36 + m*d + c*d^2 := by
  obtain ⟨l,r⟩ := abs_lt.mp h
  have u := mul_pos (sub_pos.mpr r) (sub_pos.mpr l)
  have v := mul_nonneg (sub_nonneg.mpr a.le) (sq_nonneg d)
  linarith only [u,v,sq_nonneg (d+5*m)]

theorem topSign (h : s ∈ Icc 0 finish) : 0 < lossAt s thi := by
  have p := project (wide_in_domain (seed_wide centerSeeds.2))
  have e := support p (baseTop h)
  have b := cushion (d := s-Station.center.1) (WideTime.path.narrow _ centerSeeds.2) topTime.2.2.2
  change lossAt Station.center.1 thi + M (lift Station.center.1 thi)*(s-Station.center.1) +
    thi*chosen.ell*(s-Station.center.1)^2 ≤ lossAt s thi at e
  linarith only [e,b,centerMargins.2]

theorem bandSign (h : s ∈ Icc left finish) : lossAt s tlo < 0 := by
  have k : tlo ∈ Icc tlo thi := left_mem_Icc.mpr topTime.2.1.le
  have p := project (wide_in_domain (seed_wide centerSeeds.1))
  have e := support (bandBase h k) p
  change lossAt s tlo + M (lift s tlo)*(Station.center.1-s) +
    tlo*chosen.ell*(Station.center.1-s)^2 ≤ lossAt Station.center.1 tlo at e
  have d : |Station.center.1-s| ≤ 2/10^27 := by
    obtain ⟨l,r⟩ := h
    unfold left at l
    unfold finish at r
    rw [abs_le]
    constructor <;> linarith only [l,r]
  have u := mul_le_mul (WideTime.path.slope _ (bandLift h k)).le d (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at u
  have v := mul_nonneg (le_trans (by norm_num) topTime.2.2.1.le) (sq_nonneg (Station.center.1-s))
  linarith only [e,u.1,v,centerMargins.1]

end
end Domino.Motif.Eight.Trajectory
