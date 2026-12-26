module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Permutations and involutions avoiding 1324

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

/-- The involutions in the avoidance class at size n. -/
abbrev AvInv (n : ℕ) := {σ : Equiv.Perm (Fin n) // Avoids1324 σ ∧ σ * σ = 1}

attribute [local instance] fintypePerm

/-- Number of avoiding permutations. -/
def avCount (n : ℕ) : ℕ := Fintype.card (Av n)

/-- Number of avoiding involutions. -/
def avInvCount (n : ℕ) : ℕ := Fintype.card (AvInv n)

end Domino

end

/-! # Growth of 1324 avoiders
Skew concatenation and the subadditive lemma turn a uniform exponential
majorant into a bound on the actual limit and every positive-index root.
-/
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
theorem Avoids.skew_sum {a : Equiv.Perm (Fin m)} {b : Equiv.Perm (Fin n)}
    (ha : Avoids a) (hb : Avoids b) : Avoids (skew a b) := by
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
theorem count_pos (n : ℕ) : 0 < count n := by
  refine Nat.card_pos_iff.mpr ⟨⟨Fin.revPerm, ?_⟩, inferInstance⟩
  intro i j k l hij hjk _ h
  exact (not_lt_of_ge (hij.trans hjk).le (Fin.rev_lt_rev.mp h)).elim

/-- Skew concatenation preserves the two inputs. -/
theorem supermul (m n : ℕ) : count m * count n ≤ count (m+n) := by
  unfold count
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun x : Av m × Av n ↦ (⟨skew x.1.val x.2.val, x.1.property.skew_sum x.2.property⟩ :
      Av (m+n))) ?_
  intro x y h
  have e := congrArg Subtype.val h
  apply Prod.ext <;> apply Subtype.ext <;> apply Equiv.ext <;> intro i <;> apply Fin.ext
  · simpa [skew_left] using congrArg (fun f : Equiv.Perm (Fin (m+n)) ↦
      (f (Fin.castAdd n i)).val) e
  · simpa [skew_right] using congrArg (fun f : Equiv.Perm (Fin (m+n)) ↦
      (f (Fin.natAdd m i)).val) e


/-- Conclusion shared by the finite certificates. -/
def Bound (K : ℝ) : Prop :=
  ∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ n : ℕ, 0 < n → root n ≤ L) ∧ L < K

/-- Fekete's lemma on reciprocal counts. Total-length summation needs only
a constant prefactor, which disappears on taking roots. -/
theorem bound_of_majorant {C r K : ℝ} (hc : 0 < C) (hr : 0 < r) (hk : r < K)
    (major : ∀ n, (count n : ℝ) ≤ C * r ^ n) : Bound K := by
  let u := fun n ↦ (count n : ℝ)⁻¹
  have hp (n : ℕ) : 0 < (count n : ℝ) := by exact_mod_cast count_pos n
  have hn (n : ℕ) : 0 ≤ u n := inv_nonneg.mpr (hp n).le
  have hs : Submultiplicative u := by
    intro i j
    dsimp [u]
    rw [← mul_inv]
    apply inv_anti₀ (mul_pos (hp i) (hp j))
    exact_mod_cast supermul i j
  have ht := hs.tendsto_lim hn
  have hr' : r⁻¹ ≤ hs.lim := by
    have ht' : Tendsto (fun n : ℕ ↦ (C⁻¹) ^ (n : ℝ)⁻¹ * r⁻¹) atTop (𝓝 (1 * r⁻¹)) :=
      ((Real.continuous_const_rpow (inv_pos.mpr hc).ne').tendsto' 0 1
        (Real.rpow_zero _) |>.comp
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).mul_const _
    rw [one_mul] at ht'
    refine le_of_tendsto_of_tendsto ht' ht ?_
    filter_upwards [eventually_ne_atTop 0] with n h
    dsimp [u]
    rw [← Real.pow_rpow_inv_natCast (inv_nonneg.mpr hr.le) h, ← Real.mul_rpow
      (inv_nonneg.mpr hc.le) (by positivity), inv_pow, ← mul_inv]
    exact Real.rpow_le_rpow (by positivity) (inv_anti₀ (hp n) (major n)) (by positivity)
  have hl := lt_of_lt_of_le (inv_pos.mpr hr) hr'
  refine ⟨hs.lim⁻¹, ?_, ?_, lt_of_le_of_lt ?_ hk⟩
  · unfold root
    simpa [u, Real.inv_rpow, one_div] using ht.inv₀ hl.ne'
  · intro n h
    have hh := inv_anti₀ hl (hs.lim_le_rpow hn h.ne')
    simpa [root, u, Real.inv_rpow, one_div] using hh
  · simpa using inv_anti₀ (inv_pos.mpr hr) hr'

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
