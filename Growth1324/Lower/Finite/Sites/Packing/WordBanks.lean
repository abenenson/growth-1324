module

public import Growth1324.Lower.Finite.Sites.Packing.StoredWords

/-! # Which words a bank holds

`holdsBy` is `Bank.holds` with a test that also sees the number of the word. An accepted bank has exactly the words of a
range, each once, and each passes. So a read of a stored word is never a read of a missing one. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes
open SiteWords (Bank)

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

/-! ## Stored ranges -/

/-- The numbers are exactly `a, …, b-1`, each once, and every word passes the test of its number. -/
def holdsBy (ok : ℕ → ℕ → Bool) : Bank → ℕ → ℕ → Bool
  | .leaf k w, a, b => Nat.beq k a && (Nat.beq b (Nat.succ a) && ok k w)
  | .fork p l r, a, b => holdsBy ok l a (Nat.succ p) && holdsBy ok r (Nat.succ p) b

theorem holdsBy_fork {ok : ℕ → ℕ → Bool} {p a b : ℕ} {l r : Bank} (hl : holdsBy ok l a (p+1) = true)
    (hr : holdsBy ok r (p+1) b = true) : holdsBy ok (.fork p l r) a b = true := by
  change (holdsBy ok l a (p+1) && holdsBy ok r (p+1) b) = true
  rw [hl,hr]
  rfl

theorem holdsBy_lt {ok : ℕ → ℕ → Bool} {t : Bank} {a b : ℕ} (h : holdsBy ok t a b = true) : a < b := by
  induction t generalizing a b with
  | leaf k w =>
    simp only [holdsBy,Bool.and_eq_true,Nat.beq_eq] at h
    omega
  | fork p l r hl hr =>
    rw [holdsBy,Bool.and_eq_true] at h
    have x := hl h.1
    have y := hr h.2
    omega

/-- **A word of the range is there and passes.** A missing word reads as zero, so a test that refuses zero refuses it. -/
theorem holdsBy_read {ok : ℕ → ℕ → Bool} {t : Bank} {a b : ℕ} (h : holdsBy ok t a b = true) {i : ℕ} (lo : a ≤ i)
    (hi : i < b) : t.get i = some (read t i) ∧ ok i (read t i) = true := by
  induction t generalizing a b with
  | leaf k w =>
    simp only [holdsBy,Bool.and_eq_true,Nat.beq_eq] at h
    obtain rfl : i = k := by omega
    have e : (Bank.leaf i w).get i = some w := by rw [Bank.get,Nat.beq_refl]; rfl
    rw [read,e]
    exact ⟨rfl,h.2.2⟩
  | fork p l r hl hr =>
    rw [holdsBy,Bool.and_eq_true] at h
    by_cases c : i ≤ p
    · have e : (Bank.fork p l r).get i = l.get i := by rw [Bank.get,Nat.ble_eq.mpr c]; rfl
      rw [read,e]
      exact hl h.1 lo (by omega)
    have e : (Bank.fork p l r).get i = r.get i := by
      rw [Bank.get,Bool.eq_false_iff.mpr fun e ↦ c (Nat.ble_eq.mp e)]
      rfl
    rw [read,e]
    exact hr h.2 (by omega) hi

/-- The tests of the words of kept rows by their numbers. -/
def keptOk (k w : ℕ) : Bool := Nat.casesOn (motive := fun _ ↦ Bool) (Nat.mod k 2) (firstOk w) fun _ ↦ secondOk w

/-- A read of a fork is a read of the side that holds the number. -/
theorem read_left {p : ℕ} {l r : Bank} {i : ℕ} (h : i ≤ p) : read (.fork p l r) i = read l i := by
  rw [read,Bank.get,Nat.ble_eq.mpr h]
  rfl

theorem read_right {p : ℕ} {l r : Bank} {i : ℕ} (h : p < i) : read (.fork p l r) i = read r i := by
  have e : Nat.ble i p = false := Bool.eq_false_iff.mpr fun e ↦ absurd (Nat.ble_eq.mp e) (by omega)
  rw [read,Bank.get,e]
  rfl

/-- The shared numbers `keep`, 64 on a page. -/
def pageOf (t : Bank) (i : ℕ) : ℕ := Matched.force (Nat.div i 64) fun q ↦ Matched.field (read t q) 64 (Nat.mod i 64)

end Domino.Motif.Bind.Rule.Lanes
