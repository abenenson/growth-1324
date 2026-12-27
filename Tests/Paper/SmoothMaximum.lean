import Tests.Paper.ChargeFunction

/-! # The upper bound for h* near a point

Section 4.4, (31). -/

namespace PaperLower
noncomputable section

/-- (31), (eq:smooth): h*(y+δ) ≤ h*(y) + δψ(y) + δ²/1.472 for all real numbers y and δ. -/
theorem eq_smooth (y δ : ℝ) : hStar (y+δ) ≤ hStar y + δ * ψ y + δ^2 / 1.472 := by
  rw [hStar_eq (y+δ),hStar_eq y,ψ]
  refine (Domino.Transport.smooth y δ).trans_eq ?_
  ring

/-- info: 'PaperLower.eq_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_smooth

end
end PaperLower
