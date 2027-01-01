module

public import Tests.Paper.StoredTable

@[expose] public section

/-! # The lower bound, the two facts

The outline of the paper reduces the lower bound to two facts about one map G. The map is given by the stored data, and
its vectors have one coordinate for each nonempty forest with at most seven vertices. -/

open Growth1324.Lower TreeGaps RoundedParents
open Domino (stanleyWilf1324)

namespace PaperLower
noncomputable section

/-- The map G of the stored data for h = 1 - 2967/10000. See `mapG` for its definition by the rows. -/
def G (v : Shape 7 → ℝ) : Shape 7 → ℝ := mapG ForestTable.table (1 - 2967 / 10000) v

/-- There are 625 nonempty forests with at most seven vertices. -/
theorem shapes_card : Nat.card (Shape 7) = 625 := by
  have w := ForestTable.catalog
  have code_pos (I : Shape 7) : 0 < ForestTable.store.code I.val := by
    refine Nat.pos_of_ne_zero fun e ↦ I.property.1 ?_
    have back := (w.write I.val I.property.2).2.2
    rw [e,ForestTable.Store.forest_zero] at back
    exact back.symm
  have code_lt (I : Shape 7) := (w.write I.val I.property.2).1
  let f (I : Shape 7) : Fin 625 := ⟨ForestTable.store.code I.val - 1,by have := code_lt I; have := code_pos I; omega⟩
  have bij : Function.Bijective f := by
    constructor
    · intro I J e
      have e : ForestTable.store.code I.val - 1 = ForestTable.store.code J.val - 1 := congrArg Fin.val e
      have same : ForestTable.store.code I.val = ForestTable.store.code J.val := by
        have := code_pos I
        have := code_pos J
        omega
      refine Subtype.ext ?_
      rw [← (w.write I.val I.property.2).2.2,same,(w.write J.val J.property.2).2.2]
    · intro i
      have lt : i.val + 1 < 626 := Nat.succ_lt_succ i.isLt
      obtain ⟨mass,back⟩ := w.read lt
      have ne : ForestTable.store.forest (i.val + 1) ≠ [] := fun e ↦ by
        rw [e,ForestTable.Store.code_nil] at back
        exact Nat.succ_ne_zero _ back.symm
      have small := (w.of_code (back.symm ▸ lt : ForestTable.store.code (ForestTable.store.forest (i.val + 1)) < 626)).1
      exact ⟨⟨_,ne,small⟩,Fin.ext (by change ForestTable.store.code _ - 1 = i.val; rw [back]; rfl)⟩
  rw [Nat.card_eq_of_bijective f bij,Nat.card_eq_fintype_card,Fintype.card_fin]

theorem h_eq : (1 : ℝ) - ((ForestTable.price : ℚ) : ℝ) = 1 - 2967 / 10000 := by rw [price_eq]

/-- The first fact. If L ≤ 1/p² for p = 2967/10000, then there is a vector v with G(v) ≤ v and v(J) ≥ 2^(-43) for every
nonempty forest J with at most seven vertices. -/
theorem fact_vector (rate : stanleyWilf1324 ≤ 1 / (2967 / 10000 : ℝ) ^ 2) :
    ∃ v : Shape 7 → ℝ, G v ≤ v ∧ ∀ J, (2 : ℝ) ^ (-43 : ℤ) ≤ v J := by
  obtain ⟨coefficients,recursion,_⟩ := proposition_data
  obtain ⟨v,_,_,_,_,low,below⟩ := proposition_fixed ForestTable.floorSeven (p := 2967 / 10000) (by norm_num)
    (by norm_num) rate
  refine ⟨v,below G fun w hw hu ↦ ?_,low⟩
  have h := lemma_below ForestTable.table (p := ForestTable.price) (by rw [ForestTable.price]; norm_num)
    (by rw [ForestTable.price]; norm_num) coefficients recursion w hw hu
  rw [price_eq] at h
  exact h

/-- The second fact. There is no vector v with G(v) ≤ v and v(J) ≥ 2^(-43) for every nonempty forest J with at most seven
vertices. -/
theorem fact_none : ¬ ∃ v : Shape 7 → ℝ, G v ≤ v ∧ ∀ J, (2 : ℝ) ^ (-43 : ℤ) ≤ v J := by
  rintro ⟨v,le,low⟩
  obtain ⟨_,recursion,⟨data,certificate,positive⟩,_,_,loss,_⟩ := proposition_data
  rw [h_eq] at certificate
  have different : Function.Injective (shapeAt ForestTable.table) :=
    (shapeEquiv ForestTable.floorSeven ∅).symm.injective.comp recursion.different
  obtain ⟨y,values,listed,_⟩ := mapG_spec ForestTable.table different recursion.rows (1 - 2967 / 10000) v
  refine (proposition_cert _ _ _ (by norm_num) data certificate positive).2 ⟨_,y,values,fun j ↦ ?_,fun j ↦ ?_⟩
  · exact (listed j).symm.trans_le (le (shapeAt ForestTable.table j))
  · rw [loss]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (low (shapeAt ForestTable.table j))

/-- The lower half of the main theorem follows from the two facts: 1/p² = 100000000/8803089 < L. -/
theorem lower_bound : (100000000 : ℝ) / 8803089 < stanleyWilf1324 := by
  refine lt_of_not_ge fun rate ↦ fact_none (fact_vector (rate.trans_eq ?_))
  norm_num

end
end PaperLower

/-- info: 'PaperLower.shapes_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.shapes_card

/-- info: 'PaperLower.fact_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.fact_vector

/-- info: 'PaperLower.fact_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.fact_none

/-- info: 'PaperLower.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.lower_bound
