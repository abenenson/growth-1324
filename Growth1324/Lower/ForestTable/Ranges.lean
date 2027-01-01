module

public import Growth1324.Lower.ForestTable.Tests

@[expose] public section

/-!
# Tests in pieces

A test for all numbers of an interval, from tests of shorter pieces.
-/

namespace Growth1324.Lower.ForestTable

theorem below_iff {n : ℕ} {f : ℕ → Bool} : below n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => exact ⟨fun _ i h => absurd h (Nat.not_lt_zero i), fun _ => rfl⟩
  | succ n ih =>
    have e : below (n + 1) f = (f n && below n f) := rfl
    rw [e, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨a, b⟩ i h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact b i h
      · exact a
    · exact fun h => ⟨h n n.lt_succ_self, fun i k => h i (Nat.lt_trans k n.lt_succ_self)⟩

/-- f holds from a on, below b. -/
def Holds (f : ℕ → Bool) (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → f i = true

/-- The first n numbers, and then the others. -/
theorem Holds.join {f : ℕ → Bool} {a b : ℕ} (n : ℕ) (h : below n (fun i => f (Nat.add a i)) = true)
    (rest : Holds f (Nat.add a n) b) : Holds f a b := fun i l u => by
  by_cases c : i < a + n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
    exact below_iff.mp h k (by omega)
  · exact rest i (Nat.le_of_not_lt c) u

/-- The last n numbers. -/
theorem Holds.last {f : ℕ → Bool} {a b : ℕ} (n : ℕ) (h : below n (fun i => f (Nat.add a i)) = true)
    (e : Nat.add a n = b) : Holds f a b :=
  .join n h fun _ l u => absurd (Nat.lt_of_lt_of_le u (e ▸ l)) (Nat.lt_irrefl _)

theorem Holds.trans {f : ℕ → Bool} {a b c : ℕ} (h : Holds f a b) (k : Holds f b c) : Holds f a c := fun i l u => by
  by_cases d : i < b
  · exact h i l d
  · exact k i (Nat.le_of_not_lt d) u

end Growth1324.Lower.ForestTable
