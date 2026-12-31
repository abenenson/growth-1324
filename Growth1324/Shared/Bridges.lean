module

public import Growth1324.Statement
public import Growth1324.Shared.Count

/-! # The count agrees with the one used in the proofs -/

public section

open Filter Topology

namespace Growth1324

theorem avoids_iff {n : ℕ} (π : Equiv.Perm (Fin n)) : Avoids π ↔ StanleyWilf.Avoids π :=
  ⟨fun h i j k l hij hjk hkl hik hkj hjl ↦ h ⟨i,j,k,l,hij,hjk,hkl,hik,hkj,hjl⟩,
    fun h ⟨i,j,k,l,hij,hjk,hkl,hik,hkj,hjl⟩ ↦ h i j k l hij hjk hkl hik hkj hjl⟩

theorem a_eq_count (n : ℕ) : a n = StanleyWilf.count n :=
  Nat.card_congr (Equiv.subtypeEquivRight avoids_iff)

theorem roots_eq : (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) = StanleyWilf.root := by
  funext n
  rw [a_eq_count,StanleyWilf.root]

end Growth1324
