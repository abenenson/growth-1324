module

public import Growth1324.Lower.MaskedJoins.Columns

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open TreeGaps BlockRenewal
open scoped ENNReal Classical
noncomputable section
variable {B : Library} {h p : ℝ}

theorem Built.finite {f : Values B → ℝ≥0∞} (a : Built h f) {v : Values B}
    (hv : Inside v) : f v ≠ ∞ := by
  obtain ⟨_,b⟩ := a
  rw [b v hv]
  exact ENNReal.ofReal_ne_top

namespace ReadingMap
variable (L : ReadingMap B) (v : Values B)

/-- The positive split indices are lengths of complete front forests.
No two different indices encode the same split. -/
theorem splits (F : Forest) (I J : Forest) :
    (F = I ++ J ∧ I ≠ []) ↔
      ∃! i : Fin F.length, F.take (i.val+1) = I ∧ F.drop (i.val+1) = J := by
  constructor
  · rintro ⟨rfl,ne⟩
    have pos := List.length_pos_of_ne_nil ne
    let i : Fin (I ++ J).length := ⟨I.length - 1,by rw [List.length_append]; omega⟩
    have e : i.val+1 = I.length := Nat.sub_add_cancel pos
    refine ⟨i,by simp [e],?_⟩
    intro k hk
    have len := congrArg List.length hk.1
    rw [List.length_take,Nat.min_eq_left k.isLt] at len
    exact Fin.ext (by omega)
  · rintro ⟨i,⟨rfl,rfl⟩,_⟩
    refine ⟨(List.take_append_drop _ _).symm,fun eq => ?_⟩
    have len := congrArg List.length eq
    rw [List.length_take,Nat.min_eq_left i.isLt] at len
    contradiction

theorem before (A H : Forest) (i : ℕ) (lt : i < A.length) :
    L.term v h A H i =
      act (L.matrixC v (A.take i) (A.take i).length) (L.P v h (A.drop i) H) := by
  have e : quota (A.take i) A.length = (A.take i).length := by
    rw [quota,List.length_take]
    omega
  simp [term,List.take_append_of_le_length lt.le,Nat.sub_eq_zero_of_le lt.le,e]

theorem after (hh : 0 < h) (A H : Forest) (ne : A ≠ []) (j : ℕ) :
    L.term v h A H (A.length+j) =
      act (L.matrixC v (A ++ H.take j) A.length) (L.V v h (H.drop j)) := by
  have pos := List.length_pos_of_ne_nil ne
  have e : quota (A ++ H.take j) A.length = A.length := by
    rw [quota,List.length_append]
    omega
  unfold term
  rw [List.take_length_add_append,List.drop_of_length_le (by omega : A.length ≤ A.length+j),
    Nat.add_sub_cancel_left]
  simp only [e,L.p_ordinary v hh]

theorem ordinary (hh : 0 < h) (F : Forest) (i : Fin F.length) :
    L.term v h [] F (i.val+1) =
      act (L.matrixC v (F.take (i.val+1)) 1) (L.V v h (F.drop (i.val+1))) := by
  have e : quota (F.take (i.val+1)) 0 = 1 := by
    rw [quota,List.length_take]
    omega
  simp [term,e,L.p_ordinary v hh]

variable [Finite (Index B)]

theorem finite_columns (hh : PriceOK h) (hv : Inside v) (A H S : Forest) :
    L.R v h A H S ≠ ∞ ∧ L.P v h A H S ≠ ∞ ∧ L.z v h H S ≠ ∞ := by
  have sm : L.Smaller h [] H := fun _ _ _ _ _ => L.build_state hh _ _ _ _
  refine ⟨Built.finite (L.build_state hh A H S false) hv,
    Built.finite (L.build_state hh A H S true) hv,?_⟩
  have a := (L.build_open hh sm S false).add (L.build_close hh sm S) hh
  simpa only [total_add,z,Y] using (show total v _ ≠ ∞ from Built.finite a hv)

theorem real_record (hp : PriceOK (1-p)) (hv : Inside v) (i : Index B) :
    L.num hp v i = (1-p)^i.val.length * (L.z v (1-p) (L.forest i.val) []).toReal := by
  have b := L.both_directions hp hv i
  rw [← ENNReal.toReal_ofReal b.1,b.2,L.record v (sub_pos.mp hp.1),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hp.1.le _)]

end ReadingMap
end
end Growth1324.Lower.MaskedJoins
