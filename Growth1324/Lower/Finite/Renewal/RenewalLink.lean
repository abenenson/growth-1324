module

public import Growth1324.Lower.Law.Context.LocalReplay
public import Growth1324.Lower.Finite.Renewal.BackwardLaw

/-! # From signed predictor passes to the word sampler -/
@[expose] public section
namespace Domino.Transport.Gibbs.Network
open Finset Real
noncomputable section

variable {N : ℕ} {ι : Type} [Fintype ι] (d : Network N ι)

def trial (y v : ℝ) :=
  exp (price*(y*v-penalty v-65/100000) - price^2/(2*γ))

/-- One site may use cheap lower estimates for all representative prices.
The products of the rates and the initial runs must match at every site. -/
structure Billing (a : Fin 80) where
  driver : Predictor.Driver
  rates : ∀ j : Gap N, driver.Z j.val = d.Z j
  runs : ∀ j : Gap N, driver.R j.val = d.R j
  point : Gap N → Mark N ι → ℝ
  feasible : ∀ j i, point j i ∈ box
  lower : ∀ j i : Gap N, i < j → driver.M i.val j.val ≤
    ∑ r, d.M j (i,r) * trial (d.X j (i,r) - site a) (point j (i,r))

/-- A pass using a single ordinary array of earlier bounds. -/
structure Evidence (a : Fin 80) extends d.Billing a where
  passes : ∀ n, n < N → driver.Pass n
  floor : ℕ → ℝ
  nn : ∀ i ≤ N, 0 ≤ floor i
  first : floor 0 ≤ 1
  prev : ∀ n (hn : n < N), ∀ i ≤ n, (passes n hn).lower i ≤ floor i
  paid : ∀ n (hn : n < N), (1+floor (n+1)) * driver.r (n+1) ≤ (passes n hn).V (n+1)

theorem trial_le (y : ℝ) {v : ℝ} (hv : v ∈ box) :
    trial y v ≤ exp (discount y) := by
  apply exp_le_exp.mpr
  unfold discount price
  linarith only [maximum y hv]

variable {d} {a : Fin 80}

/-- Billing before division by the normalizer, preserving individual signs
of the predictor charges without requiring monotonicity of a signed bill. -/
theorem Billing.upper (e : d.Billing a) (j : Gap N) :
    e.driver.W j.val ≤ 2*d.R j + bill (d.mass j) (d.X j) a := by
  have ext : ∑ i ∈ range j.val, e.driver.Z i * e.driver.M i j.val =
      ∑ i : Gap N, e.driver.Z i.val * e.driver.M i.val j.val := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ e.driver.Z i * e.driver.M i j.val)]
    refine sum_subset (range_mono j.isLt.le) fun i _ hi ↦ ?_
    rw [e.driver.strict i _ (le_of_not_gt (mt mem_range.mpr hi)),mul_zero]
  rw [Predictor.Driver.W,e.runs j,ext,bill,Fintype.sum_prod_type]
  refine add_le_add le_rfl (sum_le_sum fun i _ ↦ ?_)
  rw [e.rates]
  by_cases hi : i < j
  · refine (mul_le_mul_of_nonneg_left (e.lower j i hi) (d.positive i).le).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun r _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (trial_le _ (e.feasible j (i,r))) (d.nn j (i,r))
  · rw [e.driver.strict i.val j.val (le_of_not_gt hi),mul_zero]
    exact sum_nonneg (fun r _ ↦ mul_nonneg (d.nn j (i,r)) (exp_pos _).le)

/-- All the inequalities used by the backwards law follow from rounded
passes together with the finite per-interval lower comparisons. -/
theorem tests_of_predictor (e : ∀ a, d.Evidence a) : d.Tests := by
  intro j a
  let p := e a
  have b := p.driver.renewal N p.passes p.floor p.nn p.first p.prev p.paid j.val
    (Nat.le_of_lt_succ j.isLt)
  exact (p.rates j).symm.trans_le (b.2.trans (p.upper j))

/-- The reconstructed variant allows a different local bound in every
pass, using the exact same interval price comparisons. -/
structure Rebuilt (d : Network N ι) (a : Fin 80) extends d.Billing a where
  menu : Motif.Menu
  frozen : Motif.Frozen menu
  chain : Motif.Chain frozen
  state : ℕ → Motif.Record
  initial : (state 0).trigger = .nil
  check : ∀ n < N, chain.Terminal driver state n

theorem tests_of_reconstruction (e : ∀ a, d.Rebuilt a) : d.Tests := by
  intro j a
  let p := e a
  have b := p.chain.renewal p.driver p.state N p.initial p.check j.val
    (Nat.le_of_lt_succ j.isLt)
  exact (p.rates j).symm.trans_le (b.2.trans (p.upper j))

end
end Domino.Transport.Gibbs.Network
