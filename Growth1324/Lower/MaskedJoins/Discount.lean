module

public import Growth1324.Lower.MaskedJoins.Peel

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open BlockRenewal TreeGaps
open scoped ENNReal Classical
noncomputable section
variable {B : Library} {v : Index B → ℝ} {h : ℝ}

def discount (h : ℝ) (v : Index B → ℝ) :=
  ∑' j : Fin B.m, v (flat j) * h ^ (j.val + 1)

theorem discount_one (v : Index B → ℝ) : discount 1 v = U v := by
  simp [discount,U]

theorem discount_bounds (lo : 0 ≤ h) (hi : h ≤ 1) (nv : 0 ≤ v) :
    0 ≤ discount h v ∧ discount h v ≤ U v := by
  simp only [discount,U,tsum_fintype]
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (nv _) (pow_nonneg lo _)
  · exact Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_right (nv _) (pow_le_one₀ lo hi)

namespace ReadingMap
variable (L : ReadingMap B)

theorem singles_flat (i : Index B) (s : Singles i) : ∃ j, flat j = i := by
  have eq := List.eq_replicate_of_mem s
  have le : i.val.length ≤ B.m := by
    have b := i.property.2.1
    rw [eq] at b
    simpa [vertices,B.one] using b
  have pos := List.length_pos_of_ne_nil i.property.1
  refine ⟨⟨i.val.length - 1,by omega⟩,Subtype.ext ?_⟩
  change List.replicate (i.val.length - 1 + 1) B.single = i.val
  rw [Nat.sub_add_cancel pos,← eq]

theorem flat_volume (w : Index B → ℝ≥0∞) :
    vol Singles w = ∑' j : Fin B.m, w (flat j) := by
  rw [vol_map (P := fun _ => True) flat w ?_ ?_ ?_]
  · simp [vol]
  · intro j _
    simp [Singles,flat]
  · exact fun _ _ _ _ e => flat_inj e
  · intro i hi
    obtain ⟨j,e⟩ := singles_flat i hi
    exact ⟨j,trivial,e⟩

theorem single_returns (lo : 0 ≤ h) (nv : 0 ≤ v) :
    vol Singles (fun i : Index B => nn v i * ENNReal.ofReal (h^i.val.length)) =
      ENNReal.ofReal (discount h v) := by
  rw [flat_volume,discount,ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (nv _) (pow_nonneg lo _)) Summable.of_finite]
  refine tsum_congr fun j => ?_
  rw [ENNReal.ofReal_mul (nv _),show (flat (D := B) j).val.length = j.val+1 by simp [flat]]
  rfl

theorem return_ratio (lo : 0 ≤ h) (nv : 0 ≤ v) (A : Forest) :
    (∑' i : Index B, nn v i * ENNReal.ofReal (loop h A (L.forest i.val))) =
      if A = [] then 0 else ENNReal.ofReal (discount h v) := by
  by_cases e : A = []
  · simp [loop_block,e]
  rw [ite_eq_right e,← single_returns lo nv]
  apply tsum_congr
  intro i
  by_cases f : Singles i <;> simp [L.loop_block,e,f]

theorem loop_nn (lo : 0 ≤ h) (A S : Forest) : 0 ≤ loop h A S := by
  by_cases a : A = []
  · subst A
    cases S with
    | nil => simp [loop]
    | cons x S => rw [loop_idle]
  rw [loop_active h a]
  split <;> positivity

theorem return_factor (lo : 0 ≤ h) (hi : h ≤ 1) (nv : 0 ≤ v) (uv : U v < 1)
    (A : Forest) :
    (1 - ∑' i : Index B, nn v i * ENNReal.ofReal (loop h A (L.forest i.val)))⁻¹ =
      if A = [] then 1 else ENNReal.ofReal (1 - discount h v)⁻¹ := by
  have b := discount_bounds lo hi nv
  rw [L.return_ratio lo nv A,ENNReal.ofReal_inv_of_pos (sub_pos.mpr (b.2.trans_lt uv)),
    ENNReal.ofReal_sub _ b.1,ENNReal.ofReal_one]
  split <;> simp

end ReadingMap
end
end Growth1324.Lower.MaskedJoins
