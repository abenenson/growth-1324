module

public import Growth1324.Lower.Finite.Labels.WalkFacts

/-! # Every record that is read is there

The stored labels and the pages of the index answer zero for a word that is missing. Here every word that a label below
60000 reads is shown to be stored, so that no statement of `Growth1324.Lower.Finite.Labels.WalkFacts` rests on such a zero.

A missing word of labels would read as zero, and all 1875 words are positive. A missing page would lie past the
end of its list, and the two lists are long enough. Inside a word, a label with two zero pointers would be a
second copy of label 1 beyond the first two places, so no such pair occurs there. -/
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real
open Forest Checker Checker.Direct Checker.Direct.Cuts

private theorem words_positive : ((List.range 1875).all fun q ↦ Nat.blt 0 (menuAt q)) = true := by
  decide +kernel

/-- **The word of each label is stored.** The part exists and its word is not the zero of the last case. -/
theorem word_present {i : ℕ} (hi : i < 60000) : i/32/128 < 15 ∧ 0 < menuAt (i/32) := by
  have q : i/32 < 1875 := by omega
  exact ⟨by omega,Nat.blt_eq.mp (List.all_eq_true.mp words_positive _ (List.mem_range.mpr q))⟩

theorem pages_length : slots.length = 118 ∧ firsts.length = 29 := by decide +kernel

/-- **The page of each label is stored**, so a zero there says that the label has no row. -/
theorem page_present {i : ℕ} (hi : i < 60000) : ∃ x, slots[i/512]? = some x ∧ slots.getD (i/512) 0 = x := by
  have lt : i/512 < slots.length := by rw [pages_length.1]; omega
  have e := List.getElem?_eq_getElem lt
  exact ⟨_,e,by rw [List.getD_eq_getElem?_getD,e,Option.getD_some]⟩

/-- The page of each row is stored too. -/
theorem first_present {k : ℕ} (hk : k < 14743) : k/512 < firsts.length := by rw [pages_length.2]; omega

theorem one_leaf : pointer 0 1 = 0 ∧ pointer 1 1 = 0 := by decide +kernel

/-- **No label after the first two has an empty record.** -/
theorem record_present {i : ℕ} (one : 1 < i) (hi : i < 60000) : pointer 0 i ≠ 0 ∨ pointer 1 i ≠ 0 := by
  by_contra h
  rw [not_or,not_not,not_not] at h
  have a := label_step i (by omega) hi
  have b := label_step 1 (by decide) (by decide)
  rw [h.1,h.2] at a
  rw [one_leaf.1,one_leaf.2] at b
  exact absurd (label_apart i hi 1 (by decide) (a.trans b.symm)) (by omega)

end Domino.Motif.Bind.Rule.Real
