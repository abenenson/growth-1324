module

public import Growth1324.Upper.Bound
public import Tests.Paper.Upper.EntropyBound
public import Tests.Paper.Upper.SurvivalOfRows

@[expose] public section

/-! # The finite check

The proposition on the finite check. The last theorem puts the printed statements together:
`proposition_entropybound`, `proposition_rows` and `proposition_uppercheck` give the upper bound for L. -/

noncomputable section
open Growth1324.Upper Finset
open scoped Classical

namespace PaperUpper

/-- The reader of the data. -/
abbrev dataReader : Reader := entries.reader
/-- The number u of the data. -/
def dataU : ℝ := entries.u / 2 ^ 26
/-- The number t of the data. -/
def dataT : ℝ := entries.t / 2 ^ 26
/-- The numbers ω_i of the data. -/
def dataω (i : Mask) : ℝ := entries.h i / 2 ^ 26

/-- **Proposition (The finite check).** The data have the properties (C1) to (C4). -/
theorem proposition_uppercheck :
    ((0 < dataReader.s ∧ dataReader.s < 1 ∧ 0 < dataU ∧ 0 < dataT ∧ dataReader.r 0 = 1) ∧
      ∀ i, 0 < dataReader.q i ∧ dataReader.q i < 1 ∧ 0 < dataReader.r i ∧ dataReader.r i ≤ 1 ∧ 0 < dataω i) ∧
    (∀ i, dataU * dataReader.r i * dataω (up i) ≤ dataReader.q i * dataω i ∧
      dataT * dataω (down i) ≤ (1 - dataReader.q i) * dataω i) ∧
    (∀ B : Domino.Forest, B ≠ .nil → size B ≤ 9 → ∀ i, Site i →
      (back dataReader)^[7]
        (fun j => child dataReader B j - dataReader.r (before 1 B) * child dataReader (trim B) j) i ≤ 0) ∧
    100 < 1197 * (dataReader.α * dataReader.s * dataU * dataT) := by
  have nonzero := entries.bound
  have hu : 0 < entries.u := Nat.pos_of_ne_zero fun h => by simp [h] at nonzero
  have ht : 0 < entries.t := Nat.pos_of_ne_zero fun h => by simp [h] at nonzero
  have u0 : (0 : ℝ) < entries.u := by exact_mod_cast hu
  have t0 : (0 : ℝ) < entries.t := by exact_mod_cast ht
  have h0 : ∀ i, (0 : ℝ) < entries.h i := fun i => by exact_mod_cast entries.h_pos i
  refine ⟨⟨⟨dataReader.s_pos, dataReader.s_lt, by unfold dataU; positivity, by unfold dataT; positivity,
      dataReader.r_zero⟩, fun i => ⟨dataReader.q_pos i, dataReader.q_lt i, dataReader.r_pos i, dataReader.r_le i,
      by unfold dataω; have := h0 i; positivity⟩⟩, fun i => ⟨?_, ?_⟩,
    passes_of_equations entries columns start_equations gap_equations, ?_⟩
  · have h : (entries.u : ℝ) * entries.r i * entries.h (up i) ≤ 2 ^ 26 * entries.q i * entries.h i := by
      exact_mod_cast entries.opened i
    change (entries.u / 2 ^ 26 : ℝ) * (entries.r i / 2 ^ 26) * (entries.h (up i) / 2 ^ 26) ≤
      entries.q i / 2 ^ 26 * (entries.h i / 2 ^ 26)
    calc _ = (entries.u : ℝ) * entries.r i * entries.h (up i) / (2 ^ 26 * 2 ^ 26 * 2 ^ 26) := by ring
      _ ≤ 2 ^ 26 * entries.q i * entries.h i / (2 ^ 26 * 2 ^ 26 * 2 ^ 26) := by gcongr
      _ = _ := by ring
  · have cast : ((2 ^ 26 - entries.q i : ℕ) : ℝ) = 2 ^ 26 - entries.q i := by
      rw [Nat.cast_sub (by have := entries.q_le i; omega)]
      norm_num
    have h : (entries.t : ℝ) * entries.h (down i) ≤ ((2 ^ 26 - entries.q i : ℕ) : ℝ) * entries.h i := by
      exact_mod_cast entries.closed i
    rw [cast] at h
    change (entries.t / 2 ^ 26 : ℝ) * (entries.h (down i) / 2 ^ 26) ≤
      (1 - entries.q i / 2 ^ 26) * (entries.h i / 2 ^ 26)
    calc _ = (entries.t : ℝ) * entries.h (down i) / (2 ^ 26 * 2 ^ 26) := by ring
      _ ≤ (2 ^ 26 - entries.q i) * entries.h i / (2 ^ 26 * 2 ^ 26) := by gcongr
      _ = _ := by ring
  · have bound : (100 : ℝ) * (2 ^ 26) ^ 4 < 1197 * entries.α * entries.s * entries.u * entries.t := by
      exact_mod_cast entries.bound
    rw [show dataReader.α = entries.α / 2 ^ 26 from entries.α_eq]
    change (100 : ℝ) < 1197 * ((entries.α / 2 ^ 26 : ℝ) * (entries.s / 2 ^ 26) * (entries.u / 2 ^ 26) *
      (entries.t / 2 ^ 26))
    calc (100 : ℝ) = 100 * (2 ^ 26) ^ 4 / (2 ^ 26) ^ 4 := by norm_num
      _ < 1197 * entries.α * entries.s * entries.u * entries.t / (2 ^ 26) ^ 4 := by gcongr
      _ = _ := by ring

/-- The upper bound from the printed statements: (C1), (C3) and `proposition_rows` give `eq:rowbound`, (C2) and
`proposition_entropybound` give L ≤ 1/(α s u t), and by (C4) this number is less than 1197/100. -/
theorem upper_bound_of_statements : Growth1324.Forest.Strip.L < 1197 / 100 := by
  obtain ⟨⟨⟨_, _, u0, t0, _⟩, each⟩, potential, test, last⟩ := proposition_uppercheck
  refine (proposition_entropybound dataReader dataω dataU dataT u0 t0 (fun i => (each i).2.2.2.2) potential _
    (proposition_rows dataReader 7 test)).trans_lt ?_
  have pos : 0 < dataReader.α * dataReader.s * dataU * dataT := by linarith
  rw [div_lt_iff₀ pos]
  linarith

end PaperUpper

/-- info: 'PaperUpper.proposition_uppercheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.proposition_uppercheck

/-- info: 'PaperUpper.upper_bound_of_statements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.upper_bound_of_statements
