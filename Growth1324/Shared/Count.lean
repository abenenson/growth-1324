module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Permutations avoiding 1324

The four witnesses are ordered positions. The inequalities on their images
specify the classical pattern, with no adjacency condition.
-/

@[expose] public section
namespace Domino

/-- No subsequence with relative order 1324. -/
def Avoids1324 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → σ i < σ k → σ k < σ j → σ j < σ l → False

instance {n : ℕ} (σ : Equiv.Perm (Fin n)) : Decidable (Avoids1324 σ) :=
  inferInstanceAs (Decidable (∀ i j k l, i < j → j < k → k < l →
    σ i < σ k → σ k < σ j → σ j < σ l → False))

/-- The ordinary avoidance class at size n. -/
abbrev Av (n : ℕ) := {σ : Equiv.Perm (Fin n) // Avoids1324 σ}

attribute [local instance] fintypePerm

/-- Number of avoiding permutations. -/
def avCount (n : ℕ) : ℕ := Fintype.card (Av n)

end Domino

end

/-! # The count and its roots -/
@[expose] public section
namespace StanleyWilf

open Filter Topology

/-- Avoidance on ordered positions and values. -/
def Avoids {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → π i < π k → π k < π j → π j < π l → False

/-- Permutations avoiding 1324. -/
abbrev Av (n : ℕ) := {π : Equiv.Perm (Fin n) // Avoids π}

/-- Number of avoiders, including the empty permutation. -/
noncomputable def count (n : ℕ) : ℕ := Nat.card (Av n)

/-- The nth root of the avoidance count. -/
noncomputable def root (n : ℕ) : ℝ := (count n : ℝ) ^ (1 / (n : ℝ))

/-- The decreasing permutation avoids 1324. -/
theorem count_pos (n : ℕ) : 0 < count n := by
  refine Nat.card_pos_iff.mpr ⟨⟨Fin.revPerm, ?_⟩, inferInstance⟩
  intro i j k l hij hjk _ h
  exact (not_lt_of_ge (hij.trans hjk).le (Fin.rev_lt_rev.mp h)).elim

end StanleyWilf

end

/-! # Kernel evaluations at small sizes -/

public section
namespace Domino

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem avCount_0 : avCount 0 = 1 := by decide +kernel

theorem avCount_1 : avCount 1 = 1 := by decide +kernel

theorem avCount_2 : avCount 2 = 2 := by decide +kernel

theorem avCount_3 : avCount 3 = 6 := by decide +kernel

theorem avCount_4 : avCount 4 = 23 := by decide +kernel

end Domino
