module

public import Growth1324.Upper.Entropy
public import Growth1324.Upper.Equations.Gaps.BackwardSteps
public import Growth1324.Upper.Equations.Gaps.Checks
public import Growth1324.Upper.Equations.Meaning.StartEquations
public import Growth1324.Upper.Survival.Step

@[expose] public section

/-! # The upper bound

`bound_of_passes` puts two steps together. If the backward test passes for the reader of the table, then `survivalStep`
gives the survival bound for all first rows, also those with unmatched signs, and `entropyStep` turns it into
`L ≤ 1 / (α s u t)`. The inequality `Entries.bound` compares this number with `1197/100`.

The stored numbers satisfy the equations of first descents, of survival and of the seven gaps. So the backward test
passes for the reader of the table, and `upper_bound` follows. -/

namespace Growth1324.Upper

/-- If the backward test with seven gaps passes for the reader of a table, then `L < 1197/100`. -/
theorem bound_of_passes (N : Entries) : Passes N.reader 7 → Growth1324.Forest.Strip.L < 1197 / 100 := by
  intro passes
  obtain ⟨C, hC, survival⟩ := survivalStep N.reader 7 passes
  have bound : (100 : ℝ) * (2 ^ 26) ^ 4 < 1197 * N.α * N.s * N.u * N.t := by exact_mod_cast N.bound
  have nonzero := N.bound
  have hu : 0 < N.u := Nat.pos_of_ne_zero fun h => by simp [h] at nonzero
  have ht : 0 < N.t := Nat.pos_of_ne_zero fun h => by simp [h] at nonzero
  have hs : 0 < N.s := Nat.pos_of_ne_zero fun h => by simp [h] at nonzero
  have hα : 0 < N.α := Nat.pos_of_ne_zero fun h => by simp [h] at nonzero
  have u0 : (0 : ℝ) < N.u := by exact_mod_cast hu
  have t0 : (0 : ℝ) < N.t := by exact_mod_cast ht
  have s0 : (0 : ℝ) < N.s := by exact_mod_cast hs
  have a0 : (0 : ℝ) < N.α := by exact_mod_cast hα
  have opens : ∀ i, (N.u / 2 ^ 26 : ℝ) * N.reader.r i * N.h (up i) ≤ N.reader.q i * N.h i := by
    intro i
    have h : (N.u : ℝ) * N.r i * N.h (up i) ≤ 2 ^ 26 * N.q i * N.h i := by exact_mod_cast N.opened i
    change (N.u / 2 ^ 26 : ℝ) * (N.r i / 2 ^ 26) * N.h (up i) ≤ N.q i / 2 ^ 26 * N.h i
    calc _ = (N.u : ℝ) * N.r i * N.h (up i) / (2 ^ 26 * 2 ^ 26) := by ring
      _ ≤ 2 ^ 26 * N.q i * N.h i / (2 ^ 26 * 2 ^ 26) := by gcongr
      _ = _ := by ring
  have closes : ∀ i, (N.t / 2 ^ 26 : ℝ) * N.h (down i) ≤ (1 - N.reader.q i) * N.h i := by
    intro i
    have cast : ((2 ^ 26 - N.q i : ℕ) : ℝ) = 2 ^ 26 - N.q i := by
      rw [Nat.cast_sub (by have := N.q_le i; omega)]
      norm_num
    have h : (N.t : ℝ) * N.h (down i) ≤ ((2 ^ 26 - N.q i : ℕ) : ℝ) * N.h i := by exact_mod_cast N.closed i
    rw [cast] at h
    change (N.t / 2 ^ 26 : ℝ) * N.h (down i) ≤ (1 - N.q i / 2 ^ 26) * N.h i
    calc _ = (N.t : ℝ) * N.h (down i) / 2 ^ 26 := by ring
      _ ≤ (2 ^ 26 - N.q i) * N.h i / 2 ^ 26 := by gcongr
      _ = _ := by ring
  have step := entropyStep N.reader (fun i => N.h i) (N.u / 2 ^ 26) (N.t / 2 ^ 26) C
    (fun i => by exact_mod_cast N.h_pos i) (by positivity) (by positivity) hC opens closes survival
  refine step.trans_lt ?_
  rw [N.α_eq]
  change 1 / ((N.α / 2 ^ 26 : ℝ) * (N.s / 2 ^ 26) * (N.u / 2 ^ 26) * (N.t / 2 ^ 26)) < 1197 / 100
  rw [div_lt_iff₀ (by positivity)]
  calc (1 : ℝ) = 100 * (2 ^ 26) ^ 4 / (100 * (2 ^ 26) ^ 4) := by norm_num
    _ < 1197 * N.α * N.s * N.u * N.t / (100 * (2 ^ 26) ^ 4) := by gcongr
    _ = _ := by ring

/-- **The upper bound.** The growth rate of the permutations that avoid 1324 is less than `1197/100`. -/
theorem upper_bound : Growth1324.Forest.Strip.L < 1197 / 100 :=
  bound_of_passes entries (passes_of_equations entries columns start_equations gap_equations)

end Growth1324.Upper
