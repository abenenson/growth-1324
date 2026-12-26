import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The recorded size of each free-gap column is reached at a site, the words have no bits past the
last site, and the sizes stay inside the two limits of a packed column. -/

namespace GapColumns
open PayPack PayBlocks

theorem peaksOK : (List.finRange 26).all (fun j =>
    Nat.blt (peaks.getD j.val 16796) 16796 &&
      hits bias PayOrig.columns.psi j (peaks.getD j.val 16796)) = true := by decide +kernel

theorem peak_site (j : Fin 26) : ∃ k, k < 16796 ∧ hits bias PayOrig.columns.psi j k = true := by
  have z := List.all_eq_true.mp peaksOK j (List.mem_finRange j)
  rw [Bool.and_eq_true] at z
  exact ⟨_,Nat.le_of_ble_eq_true z.1,z.2⟩

theorem joinsOK : (List.finRange 26).all (fun j => joinOK 480 16796 gapOffset
    (PayOrig.columns.psi j) [(16796,(PayOrig.columns.psi j).2)]) = true := by decide +kernel

theorem joins (j : Fin 26) : joinOK 480 16796 gapOffset (PayOrig.columns.psi j)
    [(16796,(PayOrig.columns.psi j).2)] = true :=
  List.all_eq_true.mp joinsOK j (List.mem_finRange j)

theorem positive : (List.finRange 26).all (fun j =>
    decide (0 ≤ (PayOrig.columns.psi j).2)) = true := by decide +kernel

theorem size_pos (j : Fin 26) : 0 ≤ (PayOrig.columns.psi j).2 :=
  of_decide_eq_true (List.all_eq_true.mp positive j (List.mem_finRange j))

end GapColumns
