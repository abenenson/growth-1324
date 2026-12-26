module

public import Tests.Support.Shared.CountBridge
public import Growth1324.Shared.Count

/-! # Controls for the count bridge

Each section has statements the bridge must satisfy and statements showing what a
weaker check would miss.
-/

@[expose] public section
namespace Unified1324.LowerCount.Controls
open Filter Topology

/-! ## Length zero and small lengths -/

/-- The empty permutation counts. -/
theorem count_zero : av1324Count 0 = 1 :=
  (count_eq 0).symm.trans Domino.avCount_0

theorem root_zero : av1324Root 0 = 1 := by
  rw [av1324Root, Nat.cast_zero, div_zero, Real.rpow_zero]

/-- The root at length zero is 1 for every count, so it cannot check the empty case. -/
theorem root_zero_blind (c : ℕ) : (c : ℝ) ^ (1 / ((0 : ℕ) : ℝ)) = 1 := by
  rw [Nat.cast_zero, div_zero, Real.rpow_zero]

/-- Every pattern of length four gives these values, so they do not identify 1324. -/
theorem small_counts :
    av1324Count 1 = 1 ∧ av1324Count 2 = 2 ∧ av1324Count 3 = 6 ∧ av1324Count 4 = 23 :=
  ⟨(count_eq 1).symm.trans Domino.avCount_1, (count_eq 2).symm.trans Domino.avCount_2,
    (count_eq 3).symm.trans Domino.avCount_3, (count_eq 4).symm.trans Domino.avCount_4⟩

/-! ## Inverse conventions -/

theorem avoids_symm {n : ℕ} {π : Equiv.Perm (Fin n)} (h : Avoids π) : Avoids π.symm := by
  intro i j k l hij hjk hkl hik hkj hjl
  refine h (π.symm i) (π.symm k) (π.symm j) (π.symm l) hik hkj hjl ?_ ?_ ?_
  · rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- 1324 is its own inverse, so reading values as positions keeps the class. -/
theorem avoids_inv {n : ℕ} (π : Equiv.Perm (Fin n)) : Avoids π⁻¹ ↔ Avoids π := by
  rw [Equiv.Perm.inv_def]
  constructor
  · intro h
    have h' := avoids_symm h
    rwa [Equiv.symm_symm] at h'
  · exact avoids_symm

/-- The class with the inverse convention on the lower side. -/
def inverseLower (n : ℕ) :
    {σ : Equiv.Perm (Fin n) // Domino.Avoids1324 σ⁻¹} ≃ Av1324 n :=
  Equiv.subtypeEquivRight fun σ ↦ (avoids_iff σ⁻¹).symm.trans (avoids_inv σ)

/-- The count is the same under either convention. -/
theorem inverse_count (n : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin n) // Domino.Avoids1324 σ⁻¹} = av1324Count n :=
  Nat.card_congr (inverseLower n)

/-- The predicate of the same shape for the pattern 231. -/
abbrev Avoids231 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k, i < j → j < k → π k < π i → π i < π j → False

/-- One-line notation 231, with values 1, 2, 0 counted from zero. -/
def perm231 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Inverse invariance is special to the pattern. It fails for 231. -/
theorem inverse_matters_for_231 : Avoids231 perm231⁻¹ ∧ ¬ Avoids231 perm231 :=
  ⟨by decide +kernel, fun h ↦ h 0 1 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

/-! ## Orientation -/

/-- The lower predicate rejects 1324 itself. -/
theorem pattern_rejected : ¬ Domino.Avoids1324 pattern1324 := fun h ↦
  h 0 1 2 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Reading positions from right to left gives 4231, which the predicate accepts. -/
theorem reversed_pattern_accepted :
    Domino.Avoids1324 (pattern1324 * Fin.revPerm : Equiv.Perm (Fin 4)) := by
  decide +kernel

/-- Reversing positions and values together gives 1324 again, which is rejected. -/
theorem doubly_reversed_pattern_rejected :
    ¬ Domino.Avoids1324
      (Fin.revPerm * pattern1324 * Fin.revPerm : Equiv.Perm (Fin 4)) := fun h ↦
  h 0 1 2 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A bridge with one side reversed is false. -/
theorem reversed_bridge_false :
    ¬ ∀ π : Equiv.Perm (Fin 4), Avoids π ↔ Domino.Avoids1324 (π * Fin.revPerm) := fun h ↦
  pattern_rejected ((avoids_iff _).mp ((h pattern1324).mpr reversed_pattern_accepted))

/-- Reversal carries the misoriented class onto the lower class. -/
def reversal (n : ℕ) :
    {σ : Equiv.Perm (Fin n) // Domino.Avoids1324 (σ * Fin.revPerm)} ≃ Domino.Av n :=
  Equiv.subtypeEquiv (Equiv.mulRight Fin.revPerm) fun _ ↦ Iff.rfl

/-- The misoriented class has the same count at every length. Counts cannot check
orientation, so the bridge rests on `avoids_iff`. -/
theorem reversed_count (n : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin n) // Domino.Avoids1324 (σ * Fin.revPerm)} =
      av1324Count n :=
  (Nat.card_congr (reversal n)).trans ((lower_card n).symm.trans (count_eq n))

/-! ## Uniqueness of the limit -/

/-- Limits found separately in the two developments agree. -/
theorem limits_agree {L M : ℝ} (hL : Tendsto av1324Root atTop (𝓝 L))
    (hM : Tendsto Domino.root atTop (𝓝 M)) : L = M := by
  rw [root_eq] at hM
  exact tendsto_nhds_unique hL hM

/-- No shifted value is a limit. -/
theorem shifted_limit_false {ε : ℝ} (hε : ε ≠ 0) :
    ¬ Tendsto av1324Root atTop (𝓝 (Domino.stanleyWilf1324 + ε)) := by
  intro h
  have e := tendsto_iff.mp h
  exact hε (by linarith)

/-- A different real sequence has the same limit as the roots. -/
theorem limit_blind_to_zero :
    ∃ r : ℕ → ℝ, r ≠ av1324Root ∧ Tendsto r atTop (𝓝 Domino.stanleyWilf1324) := by
  refine ⟨Function.update av1324Root 0 0, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    rw [Function.update_self, root_zero] at h0
    exact zero_ne_one h0
  · refine tendsto_root.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (Function.update_of_ne hn _ _).symm

/-- `limUnder` has a value even when nothing converges, so `limit_eq` needs `tendsto_root`. -/
theorem limUnder_needs_convergence :
    ¬ Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop (𝓝 (limUnder atTop fun n : ℕ ↦ (n : ℝ))) :=
  not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop _

end Unified1324.LowerCount.Controls
