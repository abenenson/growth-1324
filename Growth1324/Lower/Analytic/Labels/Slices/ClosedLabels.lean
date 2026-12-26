module

public import Growth1324.Lower.Markers.Cells.StateFormulas
public import Growth1324.Lower.Law.RateLaw

/-! # Every menu is closed in the sense of `Needs`

`Menu.closed` removes vertices from the front, so it reaches every suffix. `Menu.internal`
contains every proper prefix. Together they give first children, tails, prefixes and suffixes,
so the finite set of a slice can be `m.labels` itself. -/
@[expose] public section
namespace Domino.Motif.MenuNeeds
open Forest Checker.Direct.Cuts

variable (m : Menu)

/-- Repeated promotion of `p.join f` removes `p` one vertex at a time. -/
theorem suffix_aux (f : Forest) (n : ℕ) :
    ∀ p : Forest, nodes p ≤ n → p.join f ∈ m.labels → f ∈ m.labels := by
  induction n with
  | zero =>
    intro p hp h
    cases p with
    | nil => exact h
    | node c r => simp [nodes] at hp
  | succ n ih =>
    intro p hp h
    cases p with
    | nil => exact h
    | node c r =>
      refine ih (c.join r) ?_ ?_
      · rw [nodes] at hp
        rw [nodes_join]
        omega
      rw [join_assoc]
      exact m.closed ((Forest.node c r).join f) h

theorem suffix_mem {p f : Forest} (h : p.join f ∈ m.labels) : f ∈ m.labels :=
  suffix_aux m f (nodes p) p le_rfl h

/-- A proper prefix is the gap before the next root. The full prefix is the label. -/
theorem prefix_mem {p f : Forest} (h : p.join f ∈ m.labels) : p ∈ m.labels := by
  cases f with
  | nil => rwa [join_nil] at h
  | node c r =>
    refine m.internal _ h p ?_
    rw [Context.gaps_join,Context.scan,List.map_cons]
    exact List.mem_append_right _ List.mem_cons_self

theorem tail_mem {c a : Forest} (h : .node c a ∈ m.labels) : a ∈ m.labels :=
  suffix_mem m (p := .node c .nil) h

/-- Promotion turns the first child into a prefix, also when there is no tail. -/
theorem child_mem {c a : Forest} (h : .node c a ∈ m.labels) : c ∈ m.labels :=
  prefix_mem m (f := a) (m.closed (.node c a) h)

theorem parts_mem {u : Forest} (hu : u ∈ m.labels) {x : Forest × Forest}
    (hx : x ∈ Eight.splits u) : x.1 ∈ m.labels ∧ x.2 ∈ m.labels := by
  have e : x.1.join x.2 = u := (Eight.split_iff u x.1 x.2).mp hx
  rw [← e] at hu
  exact ⟨prefix_mem m hu,suffix_mem m hu⟩

/-- No emitted closure and no closure check is needed. -/
theorem menu_needs : Eight.Arith.Needs m.labels where
  empty := m.empty
  kids u hu x hx := by
    cases u with
    | nil => cases (show x ∈ ([] : List Forest) from hx)
    | node c a =>
      have e : x ∈ [c,a] := hx
      rcases List.mem_cons.mp e with rfl|e
      · exact child_mem m hu
      obtain rfl := List.mem_singleton.mp e
      exact tail_mem m hu
  parts _ hu _ hx := parts_mem m hu hx

end Domino.Motif.MenuNeeds
