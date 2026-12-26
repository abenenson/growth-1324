module

public import Growth1324.Shared.SkewSum
public import Growth1324.Shared.Encoding
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Fekete's lemma -/

public section
namespace Domino
open Filter Topology

/-- Fekete's lemma for the reciprocal counts, bounded away from zero after rooting. -/
theorem ordinary_growth_rate :
    ∃ L : ℝ, 0 < L ∧ Tendsto root atTop (𝓝 L) ∧ ∀ n, root n ≤ L := by
  let u := fun n ↦ (avCount n : ℝ)⁻¹
  have hp (n : ℕ) : 0 < (avCount n : ℝ) := by exact_mod_cast avCount_pos n
  have hn (n : ℕ) : 0 ≤ u n := inv_nonneg.mpr (hp n).le
  have hs : Submultiplicative u := by
    intro i j
    dsimp [u]
    rw [← mul_inv]
    apply inv_anti₀ (mul_pos (hp i) (hp j))
    exact_mod_cast supermul i j
  have ht := hs.tendsto_lim hn
  have hr : (16 : ℝ)⁻¹ ≤ hs.lim := by
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ne_atTop 0] with n h
    rw [← Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ 16⁻¹ by positivity) h, inv_pow]
    apply Real.rpow_le_rpow (by positivity) (inv_anti₀ (hp n) ?_) (by positivity)
    exact_mod_cast avCount_le n
  have hl := lt_of_lt_of_le (by positivity : (0 : ℝ) < 16⁻¹) hr
  have hb (n : ℕ) (h : n ≠ 0) : root n ≤ hs.lim⁻¹ := by
    simpa [root, u, Real.inv_rpow, one_div] using inv_anti₀ hl (hs.lim_le_rpow hn h)
  refine ⟨_, inv_pos.mpr hl, ?_, ?_⟩
  · unfold root
    simpa [root, u, Real.inv_rpow, one_div] using ht.inv₀ hl.ne'
  · intro n
    by_cases h : n = 0
    · simpa [h, root, avCount_1] using hb 1 one_ne_zero
    exact hb n h

/-- The ordinary Stanley–Wilf limit, specified independently as the
supremum of all finite roots. -/
noncomputable def stanleyWilf1324 : ℝ := sSup (Set.range root)

/-- Characterization of the ordinary rate without choosing a witness. -/
theorem tendsto_ordinary : Tendsto root atTop (𝓝 stanleyWilf1324) := by
  obtain ⟨L,_,ht,hb⟩ := ordinary_growth_rate
  have lub : IsLUB (Set.range root) L := by
    refine ⟨?_,fun x hx ↦ le_of_tendsto ht (.of_forall fun n ↦ hx ⟨n,rfl⟩)⟩
    rintro _ ⟨i,rfl⟩
    exact hb i
  rwa [stanleyWilf1324,lub.csSup_eq (Set.range_nonempty _)]

theorem root_le_growth (n : ℕ) : root n ≤ stanleyWilf1324 := by
  obtain ⟨L,_,ht,hb⟩ := ordinary_growth_rate
  rw [tendsto_nhds_unique tendsto_ordinary ht]
  exact hb n

/-- The two-point count ensures strict growth. -/
theorem one_lt_growth : 1 < stanleyWilf1324 := by
  apply lt_of_lt_of_le _ (root_le_growth 2)
  rw [root,avCount_2]
  exact Real.one_lt_rpow (by norm_num) (by positivity)

/-- The ordinary rate controls each count without a prefactor. -/
theorem avCount_le_pow (n : ℕ) : (avCount n : ℝ) ≤ stanleyWilf1324 ^ n := by
  by_cases hn : n = 0
  · simp [hn,avCount_0]
  have h := pow_le_pow_left₀ (show 0 ≤ root n from Real.rpow_nonneg (by positivity) _)
    (root_le_growth n) n
  rwa [root,one_div,Real.rpow_inv_natCast_pow (by positivity) hn] at h

end Domino
