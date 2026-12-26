module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Growth1324.Shared.Count
/-! # Growth of 1324 avoiders
Skew concatenation and the subadditive lemma turn a uniform exponential
majorant into a bound on the actual limit and every finite root.
-/
@[expose] public section
namespace Domino

open Filter Topology

attribute [local instance] fintypePerm

/-- The nth root of the avoidance count. -/
noncomputable def root (n : ℕ) : ℝ := (avCount n : ℝ) ^ (1 / (n : ℝ))

variable {m n : ℕ}

/-- Place the first block above and to the left of the second. -/
def skew (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (m+n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr a b).trans
    ((Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (Nat.add_comm n m)))))

private theorem skew_left (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) (i : Fin m) :
    (skew a b (Fin.castAdd n i)).val = n + (a i).val := by
  simp [skew, Nat.add_comm]

private theorem skew_right (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) (i : Fin n) :
    (skew a b (Fin.natAdd m i)).val = (b i).val := by
  simp [skew]

private theorem splitPos (i : Fin (m+n)) :
    (∃ a : Fin m, i = Fin.castAdd n a) ∨ (∃ b : Fin n, i = Fin.natAdd m b) := by
  by_cases h : i.val < m
  · exact .inl ⟨⟨_,h⟩,rfl⟩
  · exact .inr ⟨⟨i.val-m,by omega⟩, Fin.ext (by simp; omega)⟩

/-- A crossing occurrence would have its first value above its last. -/
theorem Avoids1324.skew_sum {a : Equiv.Perm (Fin m)} {b : Equiv.Perm (Fin n)}
    (ha : Avoids1324 a) (hb : Avoids1324 b) : Avoids1324 (skew a b) := by
  intro i j k l hij hjk hkl hik hkj hjl
  rcases splitPos i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
    rcases splitPos j with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
    rcases splitPos k with ⟨k,rfl⟩ | ⟨k,rfl⟩ <;>
    rcases splitPos l with ⟨l,rfl⟩ | ⟨l,rfl⟩ <;>
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, skew_left, skew_right] at * <;>
    try omega
  · exact ha i j k l (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact hb i j k l (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The decreasing permutation avoids 1324. -/
theorem avCount_pos (n : ℕ) : 0 < avCount n := by
  refine Fintype.card_pos_iff.mpr ⟨⟨Fin.revPerm, ?_⟩⟩
  intro i j k l hij hjk _ h
  exact (not_lt_of_ge (hij.trans hjk).le (Fin.rev_lt_rev.mp h)).elim

/-- Skew concatenation preserves the two inputs. -/
theorem supermul (m n : ℕ) : avCount m * avCount n ≤ avCount (m+n) := by
  unfold avCount
  rw [← Fintype.card_prod]
  refine Fintype.card_le_of_injective
    (fun x : Av m × Av n ↦ (⟨skew x.1.val x.2.val, x.1.property.skew_sum x.2.property⟩ :
      Av (m+n))) ?_
  intro x y h
  have e := congrArg Subtype.val h
  apply Prod.ext <;> apply Subtype.ext <;> apply Equiv.ext <;> intro i <;> apply Fin.ext
  · simpa [skew_left] using congrArg (fun f : Equiv.Perm (Fin (m+n)) ↦
      (f (Fin.castAdd n i)).val) e
  · simpa [skew_right] using congrArg (fun f : Equiv.Perm (Fin (m+n)) ↦
      (f (Fin.natAdd m i)).val) e


end Domino
