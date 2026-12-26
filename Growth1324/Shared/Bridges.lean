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

/-- If the StanleyWilf roots converge to M ≤ K and every positive-index root is ≤ M, then every limit of the public roots is ≤ K. -/
theorem limit_le_of_exists {K : ℝ}
    (h : ∃ M : ℝ, Tendsto StanleyWilf.root atTop (𝓝 M) ∧
      (∀ n : ℕ, 0 < n → StanleyWilf.root n ≤ M) ∧ M ≤ K)
    {L : ℝ} (lim : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L)) : L ≤ K := by
  obtain ⟨M,hM,_,le⟩ := h
  rw [roots_eq] at lim
  rwa [tendsto_nhds_unique lim hM]

end Growth1324
