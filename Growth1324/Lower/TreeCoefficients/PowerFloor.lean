module

public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Powers rounded down

`floorPower s a b e` is the integer part of s * (a / b) ^ e, for a positive or negative exponent.
-/

namespace Growth1324.Lower.TreeCoefficients

def floorPower (s a b : ℕ) (e : ℤ) : ℕ :=
  if 0 ≤ e then s * a ^ e.toNat / b ^ e.toNat else s * b ^ (-e).toNat / a ^ (-e).toNat

theorem floor_ratio (s x y k : ℕ) (hs : 0 < s) :
    ((s * x ^ k / y ^ k : ℕ) : ℝ) / s ≤ ((x : ℝ) / y) ^ k := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [div_le_iff₀ hs']
  refine Nat.cast_div_le.trans (le_of_eq ?_)
  push_cast
  rw [div_pow]
  ring

/-- The rounded power, divided by the scale, is at most the power. -/
theorem power_floor (s a b : ℕ) (e : ℤ) (hs : 0 < s) (_ha : 0 < a) (_hb : 0 < b) :
    (floorPower s a b e : ℝ) / s ≤ ((a : ℝ) / b) ^ e := by
  unfold floorPower
  split
  · rename_i h
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simpa using floor_ratio s a b k hs
  · rename_i h
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -e by omega)
    obtain rfl : e = -(k : ℤ) := by omega
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div]
    simpa using floor_ratio s b a k hs

end Growth1324.Lower.TreeCoefficients

open Growth1324.Lower.TreeCoefficients
