module

public import Growth1324.Lower.Finite.Labels.PointerReads
public import Growth1324.Lower.Finite.Labels.KeptCounts

/-! # The 60000 labels and their first places

The labels are read with the pointers that the shared index of the kept rows uses, so there is no second pointer function. This
module only defines the reader for them. `Growth1324.Lower.Data.Facts.Labels.Part000` to `Growth1324.Lower.Data.Facts.Labels.Part014`
walk over the keys and `Growth1324.Lower.Finite.Labels.WalkFacts` draws the conclusions.

`keyTable_law` applies when `size ≤ 2^depth`. For a list whose keys increase, the bisection agrees with a search through the
codes from the first place on, for every code that may be asked for. -/
@[expose] public section
namespace Domino.Motif.Bind.Rule
open Forest Checker Checker.Direct Checker.Direct.Cuts

/-! ## The first place with a code -/

section
variable {left kids : ℕ → ℕ} {size : ℕ}

/-- The codes of the labels in order, each with its place. -/
def codesAt (left kids : ℕ → ℕ) (size : ℕ) : List (Code × ℕ) :=
  (List.range size).map fun i ↦ (widths (labelAt left kids i),i)

theorem codesAt_get {i : ℕ} (hi : i < size) :
    (codesAt left kids size)[i]? = some (widths (labelAt left kids i),i) := by
  rw [codesAt,List.getElem?_map,List.getElem?_range hi,Option.map_some]

/-- **The key table is the list of codes in order.** With `PickTable.Law.find_eq` a lookup returns the first
place that has the code, or nothing. -/
theorem keyTable_law (up : ∀ i, i+1 < size → keyAt left kids i < keyAt left kids (i+1)) {depth : ℕ}
    (deep : size ≤ 2^depth) : (keyTable left kids size depth).Law (codesAt left kids size) id := by
  refine ⟨fun i hi ↦ ⟨_,codesAt_get hi,labelAt_key up hi,rfl⟩,fun j a hj ↦ ?_⟩
  have lt : j < size := by
    have h := (List.getElem?_eq_some_iff.mp hj).1
    rwa [codesAt,List.length_map,List.length_range] at h
  rw [codesAt_get lt,Option.some.injEq] at hj
  subst hj
  have at' : (keyTable left kids size depth).place (keyAt left kids j) = j :=
    PickTable.seek_eq (t := keyTable left kids size depth) up lt _ _ (Nat.zero_le _)
      (by rw [Nat.zero_add]; exact lt.trans_le deep)
  exact ⟨_,labelAt_key up lt,(PickTable.hits_iff _).mpr (by rw [at']; exact ⟨lt,rfl⟩),at'.le⟩

end

/-! ## The real list -/

namespace Real

/-- The label at a place, the empty one at place zero. -/
def label : ℕ → Forest := labelAt (pointer 0) (pointer 1)

/-- The key at a place, computed from the pointers. -/
def key : ℕ → ℕ := keyAt (pointer 0) (pointer 1)

/-- The key table of all labels. -/
def names : PickTable ℕ := keyTable (pointer 0) (pointer 1) 60000 16

/-- The codes of all labels in order. -/
def codes : List (Code × ℕ) := codesAt (pointer 0) (pointer 1) 60000

/-- Labels, keys and the shared index read one and the same pointer function. -/
theorem reads_pointer : label = labelAt (pointer 0) (pointer 1) ∧ key = keyAt (pointer 0) (pointer 1) ∧
    names.key = key ∧ index.drop = pointer 2 := ⟨rfl,rfl,rfl,rfl⟩

end Real

end Domino.Motif.Bind.Rule
