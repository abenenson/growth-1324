module

public import Growth1324.Forest.Trace.Realization
public import Growth1324.Forest.Trace.Reflection

@[expose] public section

/-!
# Finite traces and partial matching

For width `h`, use `Tracks h` with `Agree`. Width zero has no edges and
only the empty bounded word. At width one the only edge is the cell.
`canonical_spec` selects the least realization in the order of path letters.

Positions and ranks start at zero. In a binary track, `true` denotes an
open and `false` a close. A pair uses the positions of both endpoint
letters. The rank of the letter at position `i` counts copies strictly
before that letter, in the original track, including unmatched copies.

Apply `align_position` to the count equality from `Agree` or its symmetric
form. On a join the shared sign with the left cell is `true`, and with the
right cell it is `false`. The resulting lookup uses the same convention
as `Pair.ends` and `pair_iff`.
-/

namespace Growth1324.Forest.Trace

theorem occ_iff {w : Bits} {x : Bool} {k i : Nat} :
    Occ w x k i ↔ w[i]? = some x ∧ (w.take i).count x = k := by
  constructor
  · rintro ⟨l, r, rfl, rfl, rfl⟩
    rw [List.getElem?_append_right le_rfl, List.take_left]
    simp
  · rintro ⟨h, e⟩
    obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
    refine ⟨w.take i, w.drop (i+1), ?_, e, by simp [Nat.min_eq_left hi.le]⟩
    rw [← hx, List.cons_getElem_drop_succ, List.take_append_drop]

/-- Transfer one endpoint in either direction, with no balance requirement. -/
theorem align_position {u v : Bits} {x : Bool} {i : Nat}
    (counts : u.count x = v.count x) (h : u[i]? = some x) :
    ∃! j, v[j]? = some x ∧ (v.take j).count x = (u.take i).count x := by
  have lt : (u.take i).count x < v.count x := by
    rw [← counts]
    obtain ⟨l, r, eq, rank, _⟩ := occ_iff.mpr ⟨h, rfl⟩
    rw [← rank, eq, List.count_append, List.count_cons_self]
    omega
  obtain ⟨j, hj⟩ := occ_exists lt
  exact ⟨j, occ_iff.mp hj, fun _ a => occ_unique (occ_iff.mpr a) hj⟩

end Growth1324.Forest.Trace
