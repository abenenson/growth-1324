module

public import Growth1324.Forest.EdgeBound.Entropy

@[expose] public section

/-!
# Strip counts and the score of a reflected law

In a partial strip, t counts contour letters across all D rows.
In the law supplied by reflection, each complete row has t vertices.
The link is the size of a profile class of partial strips.
-/

namespace Growth1324.Forest.EdgeBound
open Trace ReflectedEdge Real

variable {D t : ℕ}

/-- The trace enumeration and the bounded-track enumeration have the same members. -/
theorem strip_eq (D t : ℕ) : Strip.B D t = Cuts.B D t := by
  ext x
  rw [Strip.mem_B, Cuts.mem_B, Strip.size, ← Fin.sum_univ_eq_sum_range]
  simp only [Strip.Tests, Strip.triple, Strip.cells, Strip.joins, Nat.mul_add, Nat.mul_one]
  rfl

theorem card_zero (D : ℕ) : (Cuts.B D 0).card = 1 := by
  rw [Cuts.B_zero, Finset.card_singleton]

/-- Use any largest realized profile. The count G is its exact cardinality. -/
theorem law_count (hd : 1 ≤ D) (t : ℕ) :
    ∃ (G : ℕ) (rows : Finset Bits) (outcomes : Finset (Bits × Bits))
      (mass : ↥rows → ↥outcomes → ℝ), 1 ≤ G ∧ EdgeLaw t G rows outcomes mass ∧
        ((Cuts.B D t).card : ℝ) ≤ (t + 1 : ℝ) ^ (3*D-1) * G := by
  obtain ⟨s, _, ne, _, bound⟩ := Cuts.largest hd t
  obtain ⟨rows, outcomes, mass, law⟩ := exists_law ne
  refine ⟨_, rows, outcomes, mass, Finset.card_pos.mpr ne, law, ?_⟩
  exact_mod_cast bound

/-- The half exponent is real, even at odd total length. -/
theorem card_le (hd : 1 ≤ D) (t : ℕ) :
    ((Cuts.B D t).card : ℝ) ≤ (t + 1 : ℝ) ^ (3*D-1) * Strip.L ^ ((t : ℝ) / 2) := by
  by_cases z : t = 0
  · subst t
    simp [card_zero]
  obtain ⟨G, _, _, _, hg, law, bound⟩ := law_count hd t
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have gp : 0 < (G : ℝ) := Nat.cast_pos.mpr hg
  apply (log_le_log_iff gp (rpow_pos_of_pos Strip.L_pos _)).mp
  rw [log_rpow Strip.L_pos]
  linarith only [law.entropy, cond_le law]

/-- A single finite table witnesses both score inequalities. The two word
marginals agree and the columns distinguish shuffles of the same second word. -/
theorem exists_law_score (hd : 1 ≤ D) (ht : 1 ≤ t) :
    ∃ (G : ℕ) (rows : Finset Bits) (outcomes : Finset (Bits × Bits))
      (mass : ↥rows → ↥outcomes → ℝ), 1 ≤ G ∧ EdgeLaw t G rows outcomes mass ∧
        log Strip.L - log 4 / D - 2 * (3 * (D : ℝ) - 1) * log (t + 1 : ℝ) / t ≤
          Entropy.cond mass / t ∧ Entropy.cond mass / t ≤ log Strip.L := by
  obtain ⟨G, rows, outcomes, mass, hg, law, bound⟩ := law_count hd t
  have tp : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have gp : 0 < (G : ℝ) := Nat.cast_pos.mpr hg
  have bp : 0 < ((Cuts.B D t).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Cuts.B_nonempty hd t))
  have estimate := log_le_log bp bound
  rw [log_mul (by positivity) gp.ne', log_pow, Nat.cast_sub (show 1 ≤ 3*D by omega),
    Nat.cast_mul, Nat.cast_one] at estimate
  norm_num at estimate
  have lower := Strip.log_strip_bound hd ht
  rw [strip_eq] at lower
  refine ⟨G, rows, outcomes, mass, hg, law, ?_, ?_⟩
  · have scaled := (le_div_iff₀ tp).mp (sub_le_iff_le_add'.mpr lower)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ tp]
    linarith only [scaled, estimate, law.entropy]
  · rw [div_le_iff₀ tp, mul_comm]
    exact cond_le law

end Growth1324.Forest.EdgeBound
