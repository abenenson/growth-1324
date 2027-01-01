module

public import Growth1324.Lower.ForestTable.Bound

@[expose] public section

/-!
# A wrong list fails

`Closed` takes the list of the shapes as an argument. With the numbers 0 and 1 of the list exchanged, the claim for a
restart with the forest 196 names a row with a product that the claims no longer give. So the same rows and claims are
closed for `table.coord` and not for the exchanged list.
-/

namespace Growth1324.Lower.ForestTable
open TreeGaps ProductRows ProductRows.Table BlockRenewal TreeCoefficients TreeCoefficients.Form

theorem le_count {f : Form} {q : ℕ × ℤ × List ℕ} (m : q ∈ f) : q.1 ≤ f.count q.2.1 (q.2.2 : Multiset ℕ) := by
  induction f with
  | nil => exact (List.not_mem_nil m).elim
  | cons p f ih =>
    rw [count_cons]
    rcases List.mem_cons.mp m with rfl | m
    · rw [ite_eq_left ⟨rfl, rfl⟩]
      exact Nat.le_add_right _ _
    · exact (ih m).trans (Nat.le_add_left _ _)

theorem of_count {f : Form} {e : ℤ} {s : Multiset ℕ} (h : 0 < f.count e s) : ∃ q ∈ f, (q.2.2 : Multiset ℕ) = s := by
  induction f with
  | nil => exact (Nat.lt_irrefl 0 h).elim
  | cons p f ih =>
    by_cases c : p.2.1 = e ∧ (p.2.2 : Multiset ℕ) = s
    · exact ⟨p, List.mem_cons_self, c.2⟩
    · rw [count_cons, ite_eq_right c, Nat.zero_add] at h
      obtain ⟨q, m, k⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ m, k⟩

/-- For one exchange in the list the claims are not closed. -/
theorem wrong_list : ∃ i j, ¬ table.claims.Closed (RoundedParents.reading floorSeven ∅)
    (table.coord ∘ Equiv.swap i j) ((1 - price : ℚ) : ℝ) table.sheet := by
  refine ⟨0, 1, fun c => ?_⟩
  have r := c.restart [] (store.forest 196)
  have claim : table.claims.restart [] (store.forest 196) = [(1, 1, [6487])] := by
    change store.form (store.restart (store.code []) (store.code (store.forest 196))) = _
    rw [Store.code_nil, (catalog.read (by decide)).2]
    decide +kernel
  rw [claim, ite_eq_left rfl] at r
  revert r
  generalize eq : times (pow 0) _ = G
  intro r
  -- each monomial has the address of a coordinate, but not the one of the number 1
  have each : ∀ q ∈ G, ∃ j : Fin 411, j ≠ 1 ∧ 1 + j.val ∈ q.2.2 := by
    intro q m
    rw [← eq] at m
    simp only [times, pow, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.mem_map,
      List.mem_flatMap] at m
    obtain ⟨p, ⟨j, _, t, mt, rfl⟩, rfl⟩ := m
    refine ⟨j, ?_, List.mem_cons_self⟩
    rintro rfl
    rw [show (RoundedParents.reading floorSeven ∅).forest = fun I => I from
      funext (RoundedParents.forest_id floorSeven ∅)] at mt
    change t ∈ table.claims.peel [] (store.forest 196) (table.coord (Equiv.swap 0 1 1)).val at mt
    rw [Equiv.swap_apply_right] at mt
    have none : table.claims.peel [] (store.forest 196) (table.coord 0).val = [] := by
      change store.form (store.peel (store.code []) (store.code (store.forest 196)) (store.code (store.coord 0).val)) = _
      rw [Store.code_nil, (catalog.read (by decide)).2, (Store.coord_eq tested 0).2.2.2]
      decide +kernel
    rw [none] at mt
    exact List.not_mem_nil mt
  rcases r with w | ⟨e, i, r, form, at', w⟩
  · obtain ⟨q, m, k⟩ := of_count ((le_count (List.mem_singleton_self (1, 1, [6487]))).trans (w _ _))
    obtain ⟨j, _, h⟩ := each q m
    rw [← Multiset.mem_coe, k, Multiset.mem_coe, List.mem_singleton] at h
    omega
  · have f : table.sheet.first + i = 6487 := by
      have := congrArg (fun f : Form => f.map fun q => q.2.2) form
      simpa using this.symm
    change sheet.first + i = 6487 at f
    obtain rfl : (1 : ℤ) = e := by
      have := congrArg (fun f : Form => f.map fun q => q.2.1) form
      simpa using this
    obtain rfl : i = 5138 := by rw [first_eq] at f; omega
    obtain rfl : store.row (rows.get 5138) = r := Option.some.inj ((row_at (by decide)).symm.trans at')
    have m : ((1 : ℕ), (0 : ℤ), [2, 6484]) ∈ ofRow (store.row (rows.get 5138)) := by decide +kernel
    have le := w 1 (([2, 6484] : List ℕ) : Multiset ℕ)
    rw [count_pow] at le
    obtain ⟨q, m, k⟩ := of_count ((le_count m).trans le)
    obtain ⟨j, ne, h⟩ := each q m
    rw [← Multiset.mem_coe, k, Multiset.mem_coe] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact ne (Fin.ext (by change j.val = 1; omega))
    · omega

end Growth1324.Lower.ForestTable
