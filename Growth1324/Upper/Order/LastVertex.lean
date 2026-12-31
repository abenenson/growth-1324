module

public import Growth1324.Upper.Order.Forests

/-! # The last vertex under a new first root

The backward test compares a forest with the forest without its last vertex, `trim`, and reads the mask before that
vertex, `before`. Both follow from the forest without its first root. -/

@[expose] public section
open Domino

namespace Growth1324.Upper

theorem trees_trim_le (F : Domino.Forest) : trees (trim F) ≤ trees F := by
  induction F using trim.induct with
  | case1 => exact le_rfl
  | case2 => exact Nat.zero_le _
  | case3 c f _ => simp [trim, trees]
  | case4 c d f ih =>
    rw [trim, trees, trees]
    omega

theorem trim_join (c : Domino.Forest) {f : Domino.Forest} (h : f ≠ .nil) : trim (c.join f) = c.join (trim f) := by
  induction c with
  | nil => rfl
  | node a b _ ih =>
    rw [Domino.Forest.join, Domino.Forest.join, ← ih]
    cases e : b.join f with
    | nil =>
      have := congrArg trees e
      rw [trees_join, trees] at this
      exact absurd (trees_eq_zero.1 (by omega)) h
    | node d g => rw [trim]

/-- Without its last vertex, the new forest has the new root over the old forest without its last vertex. It has one
tree less if the last tree was a single vertex to the right of the new root. -/
theorem trim_root {t : ℕ} {F : Domino.Forest} (hF : F ≠ .nil) (ht : t ≤ trees F) :
    trim (root t F) = root (t - (trees F - trees (trim F))) (trim F) := by
  obtain ⟨c, f, rfl, rfl⟩ : ∃ c f : Domino.Forest, c.join f = F ∧ trees f = t :=
    ⟨front t F, rear t F, join_front_rear t F, by rw [trees_rear, min_eq_left ht]⟩
  rw [root_join]
  cases f with
  | nil =>
    rw [Domino.Forest.join_nil] at hF ⊢
    cases c with
    | nil => exact absurd rfl hF
    | node a b =>
      have := root_join (trim (.node a b)) .nil
      rw [Domino.Forest.join_nil] at this
      rw [trim, ← this, trees, Nat.zero_sub]
  | node d g =>
    have h : Domino.Forest.node d g ≠ .nil := by simp
    have le := trees_trim_le (.node d g)
    have n : trees (.node d g) - (trees (c.join (.node d g)) - trees (c.join (trim (.node d g)))) =
        trees (trim (.node d g)) := by
      rw [trees_join, trees_join]
      omega
    rw [trim, trim_join c h, n, root_join]

theorem trim_root_nil (t : ℕ) : trim (root t .nil) = .nil := rfl

theorem before_root_nil (t : ℕ) (i : Mask) : before i (root t .nil) = i := rfl

theorem down_up_down (i : Mask) : down (up (down i)) = down (down (up i)) := by
  revert i
  decide +kernel

/-- A closing sign can be read before a complete forest as well as after it. -/
theorem down_pass (F : Domino.Forest) (i : Mask) : down (pass i F) = pass (down i) F := by
  induction F generalizing i with
  | nil => rfl
  | node c f hc hf => rw [pass, pass, hf, hc, hc, hc, down_up_down]

theorem before_join (c : Domino.Forest) {f : Domino.Forest} (h : f ≠ .nil) (i : Mask) :
    before i (c.join f) = before (pass i c) f := by
  induction c generalizing i with
  | nil => rfl
  | node a b _ ih =>
    rw [Domino.Forest.join, pass, ← ih]
    cases e : b.join f with
    | nil =>
      have := congrArg trees e
      rw [trees_join, trees] at this
      exact absurd (trees_eq_zero.1 (by omega)) h
    | node d g => rw [before]

/-- The new root is still pending at the last opening exactly when every tree of the old forest lies over it. -/
theorem before_root {t : ℕ} {F : Domino.Forest} (hF : F ≠ .nil) (i : Mask) :
    before i (root t F) = before (if t = 0 then up i else down (up i)) F := by
  have n : trees (rear t F) = min t (trees F) := trees_rear t F
  have pos : trees F ≠ 0 := fun h => hF (trees_eq_zero.1 h)
  have e := join_front_rear t F
  rw [root]
  generalize front t F = c at e
  cases f : rear t F with
  | nil =>
    rw [f] at n e
    rw [Domino.Forest.join_nil] at e
    rw [trees] at n
    rw [ite_eq_left (by omega : t = 0), e]
    cases F with
    | nil => exact absurd rfl hF
    | node a b => rw [before]
  | node d g =>
    rw [f] at n e
    rw [trees] at n
    rw [ite_eq_right (by omega : t ≠ 0), ← e, before_join c (by simp), before, down_pass]

end Growth1324.Upper
