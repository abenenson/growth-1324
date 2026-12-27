import Growth1324.Lower.Finite.Matching.Transport.CentredPayoff

/-! # The functions h, h*, ψ and the charge φ

Section 4.4, the definitions before (31) and (32). Each one follows the page, and the theorems after it identify it
with the one in the library. -/

namespace PaperLower
open Set
noncomputable section

/-- γ = 1.18. -/
def γ : ℝ := 1.18

/-- γ' = 0.21. -/
def γ' : ℝ := 0.21

/-- ε = 0.49/4096. -/
def ε : ℝ := 0.49 / 4096

/-- 𝐞·p with 𝐞 = (0.98197, 0.189). -/
def along (p : ℝ × ℝ) : ℝ := 0.98197 * p.1 + 0.189 * p.2

/-- a(u) = 0.3888 - 0.026u + 0.0125u². -/
def aScore (u : ℝ) : ℝ := 0.3888 - 0.026 * u + 0.0125 * u^2

/-- h(u) = u²a(u). -/
def hScore (u : ℝ) : ℝ := u^2 * aScore u

/-- h*(y), the maximum of yu - h(u) over -3/4 ≤ u ≤ 5/4. It is attained by `ψ_spec`. -/
def hStar (y : ℝ) : ℝ := sSup ((fun u ↦ y*u - hScore u) '' Icc (-(3/4)) (5/4))

/-- ψ(y), the point at which this maximum is attained. By `ψ_spec` there is only one. -/
def ψ (y : ℝ) : ℝ := Domino.Transport.response y

/-- (32), (eq:charge), φ(y) = γ'(h*(y) - ε) - γ'²/(2γ). -/
def φ (y : ℝ) : ℝ := γ' * (hStar y - ε) - γ'^2 / (2*γ)

theorem γ_eq : γ = Domino.Transport.γ := by norm_num [γ,Domino.Transport.γ]

theorem γ'_eq : γ' = Domino.Transport.price := by norm_num [γ',Domino.Transport.price]

theorem ε_eq : ε = Domino.Transport.loss := by norm_num [ε,Domino.Transport.loss]

theorem along_eq (p : ℝ × ℝ) : along p = Domino.Transport.project p.1 p.2 := by
  unfold along Domino.Transport.project
  ring

theorem aScore_eq (u : ℝ) : aScore u = Domino.Transport.coeff u := by
  unfold aScore Domino.Transport.coeff
  ring

theorem hScore_eq (u : ℝ) : hScore u = Domino.Transport.penalty u := by
  rw [hScore,aScore_eq,Domino.Transport.penalty]

private theorem greatest (y : ℝ) :
    IsGreatest ((fun u ↦ y*u - hScore u) '' Icc (-(3/4)) (5/4)) (Domino.Transport.H y) := by
  constructor
  · refine ⟨Domino.Transport.response y,(Domino.Transport.optimal y).1,?_⟩
    change y * Domino.Transport.response y - hScore (Domino.Transport.response y) = _
    rw [hScore_eq,Domino.Transport.H]
  · rintro _ ⟨u,hu,rfl⟩
    change y * u - hScore u ≤ _
    rw [hScore_eq]
    exact Domino.Transport.maximum y hu

theorem hStar_eq (y : ℝ) : hStar y = Domino.Transport.H y := (greatest y).csSup_eq

theorem φ_eq (y : ℝ) : φ y = Domino.Transport.reward y := by
  rw [φ,hStar_eq,γ_eq,γ'_eq,ε_eq,Domino.Transport.reward]

/-- The maximum h*(y) is attained at ψ(y) and at no other point of the interval. -/
theorem ψ_spec (y : ℝ) :
    ψ y ∈ Icc (-(3/4)) (5/4) ∧ y * ψ y - hScore (ψ y) = hStar y ∧
      ∀ u ∈ Icc (-(3/4)) (5/4), y*u - hScore u = hStar y → u = ψ y := by
  have top : y * ψ y - hScore (ψ y) = hStar y := by
    rw [hStar_eq,hScore_eq,Domino.Transport.H,ψ]
  refine ⟨(Domino.Transport.optimal y).1,top,fun u hu e ↦ ?_⟩
  have gap := Domino.Transport.strong (Domino.Transport.optimal y) hu
  rw [← hScore_eq,← hScore_eq] at gap
  change y*u - hScore u + 368/1000*(u-ψ y)^2 ≤ y*ψ y - hScore (ψ y) at gap
  rw [top,e] at gap
  have zero : (u-ψ y)^2 = 0 := le_antisymm (by linarith only [gap]) (sq_nonneg _)
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp zero)

/-- info: 'PaperLower.hScore_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hScore_eq
/-- info: 'PaperLower.hStar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hStar_eq
/-- info: 'PaperLower.ψ_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ψ_spec
/-- info: 'PaperLower.φ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms φ_eq

end
end PaperLower
