module

public import Growth1324.GrowthRate
public import Tests.Support.Refuses

@[expose] public section

/-! # Uses of the final theorems

Accepted uses of the statements, and uses that have to be refused. `Verify.lean` writes the statements out and
checks the axioms. -/

open Filter Topology

namespace Growth1324

/-- `P` holds for every limit of the roots. -/
abbrev AnyLimit (P : ℝ → Prop) : Prop :=
  ∀ L : ℝ, Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) → P L

/-! ## Accepted -/

/-- Neither theorem has a hypothesis. -/
example : StrongGrowthRate1324 ∧ GrowthRate1324 := ⟨strong_growth_rate_1324,growth_rate_1324⟩

/-- Every limit of the roots lies between the two bounds. -/
example : AnyLimit fun L ↦ (100000000 : ℝ) / 8803089 < L ∧ L < 1197 / 100 := by
  intro L lim
  obtain ⟨M,lim',above,below,_,_⟩ := strong_growth_rate_1324
  rw [tendsto_nhds_unique lim lim']
  exact ⟨above,below⟩

/-- Two decimal bounds for readers: `11.3596 < L < 11.97`. -/
example : AnyLimit fun L ↦ (11.3596 : ℝ) < L ∧ L < 11.97 := by
  intro L lim
  obtain ⟨M,lim',above,below,_,_⟩ := strong_growth_rate_1324
  rw [tendsto_nhds_unique lim lim']
  exact ⟨lt_trans (by norm_num) above,lt_of_lt_of_eq below (by norm_num)⟩

/-- The count itself is below the power of the upper bound for every `n ≥ 1`. -/
example (n : ℕ) (pos : n ≠ 0) : (a n : ℝ) < (1197 / 100 : ℝ) ^ n := by
  obtain ⟨L,lim,_,below,_,_⟩ := strong_growth_rate_1324
  have root := (root_le_limit lim n).trans_lt below
  have pow := pow_lt_pow_left₀ root (by positivity) pos
  rwa [one_div,Real.rpow_inv_natCast_pow (by positivity) pos] at pow

/-- The count is above the power of the lower bound for all large `n`. -/
example : ∀ᶠ n : ℕ in atTop, ((100000000 : ℝ) / 8803089) ^ n < a n := by
  obtain ⟨L,lim,above,_,_,_⟩ := strong_growth_rate_1324
  filter_upwards [lim.eventually_const_lt above,eventually_ne_atTop 0] with n h pos
  have pow := pow_lt_pow_left₀ h (by positivity) pos
  rwa [one_div,Real.rpow_inv_natCast_pow (by positivity) pos] at pow

/-- A property of every limit is a property of the limit that exists. -/
example (P : ℝ → Prop) : AnyLimit P ↔
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧ P L := by
  constructor
  · intro h
    obtain ⟨L,lim⟩ := exists_limit
    exact ⟨L,lim,h L lim⟩
  · rintro ⟨L,lim,h⟩ M lim'
    rwa [tendsto_nhds_unique lim' lim]

/-- A false bound is refuted: the growth rate is not at most 2. -/
example : ¬ AnyLimit (· ≤ 2) := by
  intro h
  obtain ⟨L,lim⟩ := exists_limit
  have root := root_le_limit lim 4
  rw [first_counts.2.2.2.2.1] at root
  have pow := pow_le_pow_left₀ (by positivity) (root.trans (h L lim)) 4
  rw [one_div,Real.rpow_inv_natCast_pow (by positivity) (by norm_num)] at pow
  norm_num at pow

/-! ## Refused

The last term of each example is accepted. In each refused term one hypothesis is missing, one is weaker, or the two
are exchanged. -/

example (lower : AnyLimit (11 < ·)) (upper : AnyLimit (· < 12)) (upper' : AnyLimit (· ≤ 12))
    (lower' : AnyLimit (11 ≤ ·)) : GrowthRate1324 := by
  have _ : AnyLimit (11 ≤ ·) ∧ AnyLimit (· ≤ 12) := ⟨lower',upper'⟩
  refuses exact growth_rate_1324_of_bounds lower
  refuses with_reducible exact growth_rate_1324_of_bounds upper lower
  refuses with_reducible exact growth_rate_1324_of_bounds lower upper'
  refuses with_reducible exact growth_rate_1324_of_bounds lower' upper
  with_reducible exact growth_rate_1324_of_bounds lower upper

example (lower : (100000000 : ℝ) / 8803089 < Forest.Strip.L) (upper : Forest.Strip.L < 1197 / 100)
    (lower' : (100000000 : ℝ) / 8803089 ≤ Forest.Strip.L) (upper' : Forest.Strip.L ≤ 1197 / 100) :
    StrongGrowthRate1324 := by
  have _ := And.intro lower' upper'
  refuses exact strong_growth_rate_1324_of_bounds lower
  refuses exact growth_rate_1324
  refuses with_reducible exact strong_growth_rate_1324_of_bounds upper lower
  refuses with_reducible exact strong_growth_rate_1324_of_bounds lower upper'
  refuses with_reducible exact strong_growth_rate_1324_of_bounds lower' upper
  exact strong_growth_rate_1324_of_bounds lower upper

end Growth1324
