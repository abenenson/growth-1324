import Growth1324.Upper.Check.Rows.Copies.Shared.TierTests

/-! The copy layout is ready for every packet over the shared coefficient file. Its columns
are formed by rule, so the size of 110 records is all that is left. -/
namespace SharedRead
open Assembly Packed PacketJoin

variable {X : Tables}

theorem copyRow_small (h : X.files.maps = mapsFile) {i j : ℕ} (hi : i < 20) (hj : j < 10) :
    |copyRow X i j| < 2^50 := by
  unfold copyRow
  split
  · exact mapZ_copy h (by omega) (by omega)
  · split
    · exact mapZ_copy h (by omega) (by omega)
    · rw [abs_zero]
      norm_num

/-- Row `i` of the norm at the `j`-th field that a copy drops. -/
theorem entry_eq (i : Fin 20) (j : Fin 10) :
    CopyZ.entry (copyLayout X) i j = copyRow X i.val j.val := by
  have a : 10 ≤ 10+j.val ∧ 10+j.val < 20 := ⟨by omega,by omega⟩
  have e : (copyLayout X).H i (copyPick j) = copyRow X i.val (10+j.val-10) := ite_eq_left a
  change (copyLayout X).H i (copyPick j) * base 0 = _
  rw [e, Nat.add_sub_cancel_left]
  exact mul_one _

theorem copy_column (j : Fin 10) :
    (copyLayout X).C j = CopyZ.column (copyLayout X) j := by
  refine mirror_congr (s := 320) (r := 20) fun i hi => ?_
  have e : CopyZ.row (copyLayout X) i j = CopyZ.entry (copyLayout X) ⟨i,hi⟩ j := dite_eq_left hi
  rw [e, entry_eq]

/-- **The field `copy`** of `Checks X c`. -/
theorem copy (h : X.files.maps = mapsFile) : CopyZ.ready (copyLayout X) = true := by
  unfold CopyZ.ready CopyZ.absent
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨fun j out i => ite_eq_right fun a => ?_, copy_column, fun i => ?_⟩
  · refine out (⟨j.val-10,by omega⟩ : Fin 10) (Fin.ext ?_)
    change 10+(j.val-10) = j.val
    omega
  · have b : BlockZ.bound (copyLayout X).cap (CopyZ.entry (copyLayout X) i) ≤
        ∑ _j : Fin 10, (2^58*2^50 : ℤ) := Finset.sum_le_sum fun j _ => by
      rw [show CopyZ.entry (copyLayout X) i j = _ from entry_eq i j]
      exact mul_le_mul_of_nonneg_left (copyRow_small h i.isLt j.isLt).le
        (show (0 : ℤ) ≤ 2^58 by norm_num)
    refine b.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    change _ ≤ ((2^122 : ℕ) : ℤ)
    norm_num

end SharedRead
