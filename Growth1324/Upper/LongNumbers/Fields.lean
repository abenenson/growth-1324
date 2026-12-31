module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-! # Long numbers: the statements

A long number is a vector of fields with w bits each. These statements say what the operations on long numbers do to their
fields. This file only states them. `Operations` proves them. -/

@[expose] public section
open Finset
open scoped Classical

namespace Growth1324.Upper

/-- The long number with the fields f 0, …, f (n - 1) of w bits each. -/
def fields (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ range n, f k * 2 ^ (w * k)

/-- Sums and multiples of long numbers are taken field by field. -/
def FieldsLinear : Prop := ∀ w n a f g,
  fields w f n + fields w g n = fields w (fun k => f k + g k) n ∧ a * fields w f n = fields w (fun k => a * f k) n
/-- All products of two vectors by one multiplication. -/
def PairProduct : Prop := ∀ w m n (f g : ℕ → ℕ), 0 < n →
  fields (w * n) f m * fields w g n = fields w (fun k => f (k / n) * g (k % n)) (m * n)
/-- Selection by a mask of whole fields. -/
def Select : Prop := ∀ w n (f : ℕ → ℕ) (P : ℕ → Prop), (∀ k < n, f k < 2 ^ w) →
  fields w f n &&& fields w (fun k => if P k then 2 ^ w - 1 else 0) n = fields w (fun k => if P k then f k else 0) n
/-- Rounding down by d bits in every field. -/
def RoundDown : Prop := ∀ w d n (f : ℕ → ℕ), 0 < n → d ≤ w → (∀ k < n, f k < 2 ^ w) →
  (fields w f n >>> d) &&& fields w (fun _ => 2 ^ (w - d) - 1) n = fields w (fun k => f k / 2 ^ d) n
/-- Moving all fields up. -/
def Move : Prop := ∀ w n d (f : ℕ → ℕ),
  fields w f n <<< (w * d) = fields w (fun k => if k < d then 0 else f (k - d)) (n + d)
/-- Comparison by guard bits. -/
def Compare : Prop := ∀ w n b (f g : ℕ → ℕ), b < w → (∀ k < n, f k < 2 ^ b ∧ g k < 2 ^ b) →
  ((fields w g n + fields w (fun _ => 2 ^ b) n - fields w f n) &&& fields w (fun _ => 2 ^ b) n =
    fields w (fun _ => 2 ^ b) n ↔ ∀ k < n, f k ≤ g k)

end Growth1324.Upper
