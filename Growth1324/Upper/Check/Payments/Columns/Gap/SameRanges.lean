import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! What the comparisons of the feature rows prove for a range of sites, and how ranges join. -/

namespace GapColumns

/-- The feature rows of the sites from `a` to `b-1` are fields of the feature word. -/
def Equal (a b : ℕ) : Prop := ∀ i : Fin 16796, a ≤ i.val → i.val < b →
  GapReal.row i = (List.range 26).map fun j => P9Leaf.field 44 features (26*i.val+j)

theorem equal_of {c q a b : ℕ} (ok : rowsSame GapReal.row features c q = true)
    (ha : 64*c = a) (hb : 64*(c+q) = b) : Equal a b := fun i lo hi =>
  rowsSame_sound ok i (by omega) (by omega)

theorem Equal.append {a b c : ℕ} (l : Equal a b) (r : Equal b c) : Equal a c := fun i lo hi =>
  if h : i.val < b then l i lo h else r i (Nat.le_of_not_lt h) hi

end GapColumns
