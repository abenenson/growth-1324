module

public import Growth1324.Lower.TreeCoefficients.ClaimOutputs
public import Growth1324.Lower.ProductRows.Exclusion

@[expose] public section

/-!
# From a packet to the bound

A packet has a grid, an injective list of shapes, a sheet with its loads and payments, and the claims.
For rational r with 1/4 ≤ r < 1/2, a valid packet at r gives `1 / r ^ 2 < L`. The packet certifies inequalities at the
shapes of the list. At every other shape the map is zero.

The stored table `data/lower-table.txt` has this form. `Packet` in `TreeCoefficients.Implication` is the form with a
routed circuit and a coordinate for each shape.
-/

namespace Growth1324.Lower.TreeCoefficients
open TreeGaps RoundedParents BlockRenewal MaskedJoins ProductRows
open scoped Classical
noncomputable section
variable {m : ℕ}

structure SparsePacket (hm : 2 ≤ m) (S : Finset Tree) (n : ℕ) where
  cutoff : ℕ
  grid : Grid
  coord : Fin n → Index (RoundedParents.trees hm S)
  sheet : Sheet n
  lines : ℕ → List Sheet.Line
  incoming : Fin n → ℕ
  claims : Claims (RoundedParents.trees hm S)

structure SparsePacket.Valid {hm : 2 ≤ m} {S : Finset Tree} {n : ℕ} (C : SparsePacket hm S n) (r : ℚ) : Prop where
  root : rootCheck r C.grid.c = true
  injective : Function.Injective C.coord
  prices : ∀ d a i, C.claims.cell d a = some i → ∃ k, C.sheet.constants[i]? = some k ∧
    C.grid.Quote r m C.cutoff d a ((k : ℚ) / C.sheet.scale)
  closed : C.claims.Closed (RoundedParents.reading hm S) C.coord (1 - r) C.sheet
  loss : 8 + 5 * m ≤ C.sheet.loss
  accepted : C.sheet.Accepted C.lines C.incoming (1 - r)

variable {hm : 2 ≤ m} {S : Finset Tree} {g : Grid} {r : ℚ} {k : ℕ}

/-- The two forests of a certified entry of the grid have at most m - 1 vertices. -/
theorem Grid.Certified.sizes {A D : Forest} (h : g.Certified r m k A D) : size A ≤ m - 1 ∧ size D ≤ m - 1 := by
  cases h with
  | empty _ _ => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | step _ region _ _ _ _ _ _ => exact ⟨region.1, region.2.1⟩

/-- A tree with at most m vertices is a letter of some shape. -/
theorem used_tree {d : Tree} (le : size (MaskedJoins.children d) ≤ m - 1) :
    Used (RoundedParents.trees hm S) d := by
  have e := MaskedJoins.half_node (MaskedJoins.children d)
  rw [node_children] at e
  have v : vertices (RoundedParents.trees hm S) [d] = half d := Nat.add_zero _
  exact ⟨⟨[d], List.cons_ne_nil _ _, by rw [v]; change half d ≤ m; omega, trivial⟩, List.mem_singleton_self d⟩

/-- A quote of the grid is at most the entry of the table. -/
theorem quote_entry (lo : 1/4 ≤ (r : ℝ)) (hi : (r : ℝ) < 1/2) (root : rootCheck r g.c = true) {d a : Tree} {x : ℚ}
    (q : g.Quote r m k d a x) :
    (x : ℝ) ≤ entry (B := RoundedParents.trees hm S) (table hm S r) d a := by
  have le := (q.sound lo hi root).2
  rcases q with rfl | ⟨cert, _⟩
  · rw [Rat.cast_zero]
    exact entry_nn (table_nn hm S r) d a
  · have key := entry_key (B := RoundedParents.trees hm S) (table hm S r)
      (⟨d, used_tree cert.sizes.2⟩, ⟨a, used_tree cert.sizes.1⟩)
    exact le.trans (le_of_eq key.symm)

/-- For rational r with 1/4 ≤ r < 1/2, a valid packet at r gives `1 / r ^ 2 < L`. -/
theorem SparsePacket.bound {n : ℕ} (C : SparsePacket hm S n) (r : ℚ) (lo : 1 / 4 ≤ (r : ℝ)) (hi : (r : ℝ) < 1 / 2)
    (ok : C.Valid r) : 1 / (r : ℝ) ^ 2 < Growth1324.Forest.Strip.L := by
  let := index_finite hm S
  obtain ⟨D, lim, ⟨X⟩⟩ := endpoint hm S lo hi
  have hp := price_ok lo hi
  have low : ∀ v, Inside v → 0 ≤ C.sheet.extended (1 - r) C.coord v ∧
      C.sheet.extended (1 - r) C.coord v ≤ (reading hm S).step hp D.limit v := by
    intro v hv
    have at_list (j : Fin n) := outputs_lower (reading hm S) hp C.sheet C.coord C.claims (table hm S r)
      ok.accepted.linked ok.injective (table_nn hm S r) (fun d a i e => by
        obtain ⟨k, hk, q⟩ := ok.prices d a i e
        exact ⟨k, hk, by simpa using quote_entry (hm := hm) (S := S) lo hi ok.root q⟩) ok.closed v hv j
    rw [lim]
    have at_shape (i : Index (RoundedParents.trees hm S)) : 0 ≤ C.sheet.extended (1 - r) C.coord v i ∧
        C.sheet.extended (1 - r) C.coord v i ≤ (reading hm S).step hp (table hm S r) v i := by
      unfold Sheet.extended
      by_cases e : ∃ j, C.coord j = i
      · obtain ⟨j, rfl⟩ := e
        rw [ok.injective.extend_apply]
        exact at_list j
      · rw [Function.extend_apply' _ _ _ e]
        exact ⟨le_rfl, step_nn hp hv (table_nn hm S r) i⟩
    exact ⟨fun i => (at_shape i).1, fun i => (at_shape i).2⟩
  rcases D.alternative X lo hi low with sol | growth
  · refine (C.sheet.excludes_on (1 - r) C.lines C.incoming C.coord ok.injective ok.accepted
      ⟨_, sol.supersolution.2, fun i => ?_⟩).elim
    refine le_trans ?_ (sol.lower i)
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two ok.loss)
  · exact growth

end
end Growth1324.Lower.TreeCoefficients

open Growth1324.Lower.TreeCoefficients
