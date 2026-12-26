module

public import Tests.Support.Shared.EarlierDefinitions
public import Growth1324.Shared.Limit

/-! # The lower development counts the shared 1324 class

`Domino.avCount` enumerates its class through a chosen `Fintype` instance, while
`av1324Count` is a plain cardinality. The two avoidance predicates are the same
statement about ordered positions, so the counts agree at every length, including
zero. The roots and their limit follow.
-/

@[expose] public section
namespace Unified1324.LowerCount
open Filter Topology

/-- Both developments read a permutation as a map from positions to values. -/
theorem avoids_iff {n : ℕ} (π : Equiv.Perm (Fin n)) : Avoids π ↔ Domino.Avoids1324 π :=
  Iff.rfl

/-- The lower predicate is classical avoidance of 1324. -/
theorem lower_iff_not_contains {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Domino.Avoids1324 π ↔ ¬ Contains pattern1324 π :=
  (avoids_iff π).symm.trans (avoids_iff_not_contains π)

/-- The two classes have the same underlying permutations. -/
def equivLower (n : ℕ) : Av1324 n ≃ Domino.Av n :=
  Equiv.subtypeEquivRight avoids_iff

/-- The enumeration in the lower development is a cardinality, whichever instance it uses. -/
theorem lower_card (n : ℕ) : Domino.avCount n = Nat.card (Domino.Av n) := by
  unfold Domino.avCount
  exact Fintype.card_eq_nat_card

/-- The counts agree at every length. -/
theorem count_eq (n : ℕ) : Domino.avCount n = av1324Count n :=
  (lower_card n).trans (Nat.card_congr (equivLower n).symm)

/-- The root sequences are equal, with the same value 1 at length zero. -/
theorem root_eq : Domino.root = av1324Root := by
  funext n
  rw [Domino.root, av1324Root, count_eq]

/-- The shared roots converge to the constant of the lower development. -/
theorem tendsto_root : Tendsto av1324Root atTop (𝓝 Domino.stanleyWilf1324) := by
  rw [← root_eq]
  exact Domino.tendsto_ordinary

/-- The two growth constants are equal. Convergence is `tendsto_root`. -/
theorem limit_eq : av1324Limit = Domino.stanleyWilf1324 :=
  limit_eq_of tendsto_root

/-- The lower constant is the only limit of the shared roots. -/
theorem tendsto_iff {L : ℝ} :
    Tendsto av1324Root atTop (𝓝 L) ↔ L = Domino.stanleyWilf1324 := by
  constructor
  · intro h
    exact tendsto_nhds_unique h tendsto_root
  · rintro rfl
    exact tendsto_root

end Unified1324.LowerCount
