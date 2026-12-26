module

public import Growth1324.Lower.Finite.Sites.SharedNetwork
public import Growth1324.Lower.Analytic.Turn.Graph.FrozenCrossing

/-! The finite and analytic tests meet at the same reciprocal and the same frozen law. -/
@[expose] public section
namespace Domino.Motif.Join
open Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Transport Transport.Gibbs Column Eight Eight.Trajectory
noncomputable section

def grid : ℕ := 11000001 * 10^18

theorem rate_eq : Cuts.rate grid = reciprocal8 := by
  norm_num [Cuts.rate, grid, Checker.Direct.unit, reciprocal8]

theorem rate_pos : 0 < Cuts.rate grid := by
  rw [rate_eq]
  norm_num [reciprocal8]

theorem below {L : ℝ} (h : L < 11000001 / 1000000) : L * Cuts.rate grid < 1 := by
  calc
    L * Cuts.rate grid < (11000001 / 1000000) * Cuts.rate grid :=
      mul_lt_mul_of_pos_right h rate_pos
    _ = 1 := by rw [rate_eq]; norm_num [reciprocal8]

theorem strict_of_bound (h : (11000001 / 1000000 : ℝ) ≤ stanleyWilf1324) :
    11 < stanleyWilf1324 :=
  lt_of_lt_of_le (by norm_num) h

variable {κ : Type} [Fintype κ] {m : Menu} {B : Prices κ}
  {A : Assignment m B} {r : ℝ} {t : Frozen m}
  (hr : SmallRoot grid r)
  (test : B.Checked (Cuts.rate grid) (den grid r))
  (x y : κ → ℝ) (rangeX : ∀ i, project (x i) (y i) ∈ scores)
  (score : ∀ i j, B.score i j = x i * x j + y i * y j)
  (E : ∀ a : Fin 80, SiteProof A grid r t (fun i ↦ project (x i) (y i)) a)
  (pos : 0 < endpointSlope t (beta8 t actual.point.2.1)
    actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope)

include hr test rangeX score E pos

/-- Every finite slice is small under the contrary strict inequality.
The certified first crossing rules out exactly that statement. -/
theorem oneLaw : (11000001 / 1000000 : ℝ) ≤ stanleyWilf1324 := by
  apply le_of_not_gt
  intro h
  apply reciprocalAtActual t pos
  rw [← rate_eq]
  intro i j ij u sizes
  exact SiteProof.mass_bound hr (below h) test x y rangeX score E ij u sizes

theorem oneLaw_strict : 11 < stanleyWilf1324 :=
  strict_of_bound (oneLaw hr test x y rangeX score E pos)

end
end Domino.Motif.Join
