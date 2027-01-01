module

public import Growth1324.Lower.BlockRenewal
public import Growth1324.Lower.AlignedTransfer.Iteration

@[expose] public section

/-!
# Aligned transfer at a fixed price

* `moment_update` expands the true update with output-first coefficients `T`.
* `lower_moment` compares nonnegative lowerings. `evaluate_lower` evaluates
  the alignment cut using a finite set of actual input letters.
* `Numerator.exactFactor` and `Numerator.polynomial` supply input weights
  for `full_iterates` and `cut_iterates`. The uniform statement is `family`.
* `strict_rate` and `ordinary_limit` are conditional on a contradiction
  from that family at the indicated price. They assert no numerical instance.
-/
namespace Growth1324.Lower.AlignedTransfer
open Filter Topology

/-- What remains for a particular fixed price after the finite transfer. -/
def Obstruction (p : ℝ) : Prop :=
  0 < p → 1/4 ≤ p → p < 1/2 → Family p → False

variable {a q : ℕ}

/-- Negating strictness supplies the sole rate hypothesis used by the family.
The same quotient is used for every radius and alphabet. -/
theorem strict_rate (ha : 0 < a) (hq : 0 < q)
    (lo : 1/4 ≤ (a : ℝ) / q) (hi : (a : ℝ) / q < 1/2)
    (impossible : Obstruction ((a : ℝ) / q)) :
    (q : ℝ)^2 / (a : ℝ)^2 < Growth1324.Forest.Strip.L := by
  by_contra h
  have rate : Growth1324.Forest.Strip.L ≤ 1 / ((a : ℝ) / q)^2 := by
    rw [div_pow, one_div_div]
    exact le_of_not_gt h
  have pos : 0 < (a : ℝ) / q := div_pos (by exact_mod_cast ha) (by exact_mod_cast hq)
  exact impossible pos lo hi (family (hi.trans (by norm_num)) rate)

/-- The ordinary root limit, with the strict lower bound on that very limit. -/
theorem ordinary_limit (ha : 0 < a) (hq : 0 < q)
    (lo : 1/4 ≤ (a : ℝ) / q) (hi : (a : ℝ) / q < 1/2)
    (impossible : Obstruction ((a : ℝ) / q)) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => (Growth1324.a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
      (q : ℝ)^2 / (a : ℝ)^2 < L :=
  ⟨Growth1324.Forest.Strip.L, Growth1324.Forest.Strip.root_limit, strict_rate ha hq lo hi impossible⟩

end Growth1324.Lower.AlignedTransfer
