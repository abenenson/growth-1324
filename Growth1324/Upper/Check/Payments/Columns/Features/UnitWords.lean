import Growth1324.Upper.Check.Payments.Columns.Features.StrideMove
import Growth1324.Upper.Check.Payments.Columns.ColumnBlocks
import Growth1324.Upper.Data.Payments.Columns.AllColumns

/-! The two unit words of the payment, a one in each of 16,796 fields at strides 480 and 152.

`units_ok` proves that the original check `PayShift.ones` equals a comparison with a word built by
doubling, so refusals carry over too. -/
namespace FeatureColumns
open Packed Word22 PayPack PayBlocks

/-- The word with a one in each of its first `n ≤ 2^k` fields, by doubling and one cut. -/
def unitWord (s k n : ℕ) : ℕ := Nat.land (units s k) (Nat.sub (Nat.pow 2 (s*n)) 1)

theorem unitWord_eq {s k n : ℕ} (pos : s ≠ 0) (size : n ≤ 2^k) :
    unitWord s k n = digits s n fun _ => 1 := by
  change units s k &&& (2^(s*n)-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,units_eq]
  exact digits_first size fun _ => Nat.one_lt_two_pow pos

/-- **The original check and the comparison give the same Boolean,** for every word. -/
theorem units_ok {s n : ℕ} (k : ℕ) (pos : s ≠ 0) (size : n ≤ 2^k) (o : ℤ) :
    PayShift.ones s n o = decide (o = Int.ofNat (unitWord s k n)) := by
  have e : (PayShift.balanced s 0 n fun _ => 1).1 = Int.ofNat (unitWord s k n) := by
    rw [PayShift.balanced,build_spec,unitWord_eq pos size]
    exact (pack_eq fun _ _ => rfl).trans (cast_digits s n fun _ => 1).symm
  rw [PayShift.ones,e]

/-- **The unit word at stride 480.** -/
theorem wide_unit : PayShift.ones 480 16796 PayOrig.columns.wide = true :=
  (units_ok 15 (by decide) (by decide) _).trans (by decide +kernel)

/-- **The unit word at stride 152.** -/
theorem thin_unit : PayShift.ones 152 16796 PayOrig.columns.thin = true :=
  (units_ok 15 (by decide) (by decide) _).trans (by decide +kernel)

/-! ### Refusals -/

/-- Convert `w` to a natural (negative inputs become zero), then flip bit `k`. -/
def flipped (w : ℤ) (k : ℕ) : ℤ := Int.ofNat (Nat.xor w.toNat (Nat.pow 2 k))

/-- The one of state 8,197 set to zero, and a second one in the field of the last state. -/
theorem wide_unit_changed : PayShift.ones 480 16796
    (flipped PayOrig.columns.wide (480*8197)) = false :=
  (units_ok 15 (by decide) (by decide) _).trans (by decide +kernel)
theorem thin_unit_changed : PayShift.ones 152 16796
    (flipped PayOrig.columns.thin (152*8197)) = false :=
  (units_ok 15 (by decide) (by decide) _).trans (by decide +kernel)
theorem wide_unit_last : PayShift.ones 480 16796
    (flipped PayOrig.columns.wide (480*16795+7)) = false :=
  (units_ok 15 (by decide) (by decide) _).trans (by decide +kernel)
theorem thin_unit_last : PayShift.ones 152 16796
    (flipped PayOrig.columns.thin (152*16795+7)) = false :=
  (units_ok 15 (by decide) (by decide) _).trans (by decide +kernel)

/-- The word without its last state is right for 16,795 states and refused for 16,796. -/
theorem wide_unit_short : PayShift.ones 480 16795 (cut 480 PayOrig.columns.wide 0 16795) = true ∧
    PayShift.ones 480 16796 (cut 480 PayOrig.columns.wide 0 16795) = false :=
  ⟨(units_ok 15 (by decide) (by decide) _).trans (by decide +kernel),
    (units_ok 15 (by decide) (by decide) _).trans (by decide +kernel)⟩
theorem thin_unit_short : PayShift.ones 152 16795 (cut 152 PayOrig.columns.thin 0 16795) = true ∧
    PayShift.ones 152 16796 (cut 152 PayOrig.columns.thin 0 16795) = false :=
  ⟨(units_ok 15 (by decide) (by decide) _).trans (by decide +kernel),
    (units_ok 15 (by decide) (by decide) _).trans (by decide +kernel)⟩

/-- The two words are not exchanged. -/
theorem units_exchanged : PayShift.ones 480 16796 PayOrig.columns.thin = false ∧
    PayShift.ones 152 16796 PayOrig.columns.wide = false :=
  ⟨(units_ok 15 (by decide) (by decide) _).trans (by decide +kernel),
    (units_ok 15 (by decide) (by decide) _).trans (by decide +kernel)⟩

end FeatureColumns
