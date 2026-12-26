module

public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.SeriesLaws

/-! # Numbers written in limbs of any width

The width is a variable `w` in every statement, so no power of two is ever
evaluated. The width 384 enters only where these lemmas are applied. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Finset

theorem dig_succ (w n : ℕ) (f : ℕ → ℕ) : dig w (n+1) f = 2^(w*n)*f n+dig w n f := by
  rw [dig,sum_range_succ,add_comm,mul_comm (f n)]
  rfl

theorem dig_lt {w n : ℕ} {f : ℕ → ℕ} (h : ∀ k < n, f k < 2^w) : dig w n f < 2^(w*n) := by
  induction n with
  | zero => simp [dig]
  | succ n ih =>
    have a := ih fun k hk ↦ h k (by omega)
    have b := h n (by omega)
    rw [dig_succ,mul_add,pow_add,mul_one]
    calc 2^(w*n)*f n+dig w n f < 2^(w*n)*f n+2^(w*n) := by omega
      _ = 2^(w*n)*(f n+1) := by ring
      _ ≤ 2^(w*n)*2^w := Nat.mul_le_mul_left _ b

theorem dig_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ k < n, f k = g k) : dig w n f = dig w n g :=
  sum_congr rfl fun k hk ↦ by rw [h k (mem_range.mp hk)]

theorem dig_add (w n : ℕ) (f g : ℕ → ℕ) : dig w n f+dig w n g = dig w n fun k ↦ f k+g k := by
  simp only [dig,← sum_add_distrib,add_mul]

theorem dig_mul (w n a : ℕ) (f : ℕ → ℕ) : a*dig w n f = dig w n fun k ↦ a*f k := by
  simp only [dig,mul_sum,mul_assoc]

theorem dig_sub {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ k < n, g k ≤ f k) :
    dig w n f-dig w n g = dig w n fun k ↦ f k-g k := by
  have e : (dig w n fun k ↦ f k-g k)+dig w n g = dig w n f := by
    rw [dig_add]
    exact dig_congr fun k hk ↦ Nat.sub_add_cancel (h k hk)
  omega

theorem dig_one (w : ℕ) (f : ℕ → ℕ) : dig w 1 f = f 0 := by simp [dig]

theorem dig_first (w n : ℕ) (f : ℕ → ℕ) :
    dig w (n+1) f = f 0+2^w*dig w n fun k ↦ f (k+1) := by
  rw [dig,sum_range_succ',dig,mul_sum,mul_zero,pow_zero,mul_one,add_comm]
  congr 1
  exact sum_congr rfl fun k _ ↦ by rw [mul_add,mul_one,pow_add]; ring

/-- The first limb. -/
theorem dig_low {w n : ℕ} {f : ℕ → ℕ} (h : f 0 < 2^w) : dig w (n+1) f%2^w = f 0 := by
  rw [dig_first,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

/-- The other limbs. -/
theorem dig_high {w n : ℕ} {f : ℕ → ℕ} (h : f 0 < 2^w) : dig w (n+1) f >>> w = dig w n fun k ↦ f (k+1) := by
  rw [dig_first,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),Nat.div_eq_of_lt h,zero_add]

/-- One more limb on top. -/
theorem dig_top (w n a : ℕ) (f : ℕ → ℕ) :
    dig w n f+2^(w*n)*a = dig w (n+1) fun k ↦ if k < n then f k else a := by
  rw [dig_succ,add_comm]
  simp only [lt_irrefl,ite_false]
  exact congrArg _ (dig_congr fun k hk ↦ by simp [hk])

theorem dig_only (w n a : ℕ) : (dig w (n+1) fun k ↦ if k = 0 then a else 0) = a := by
  rw [dig_first]
  simp [dig]

/-- The limbs of any number. -/
theorem dig_limbs (w n y : ℕ) : (dig w n fun k ↦ y/2^(w*k)%2^w) = y%2^(w*n) := by
  induction n with
  | zero => simp [dig,Nat.mod_one]
  | succ n ih => rw [dig_succ,ih,mul_add,mul_one,pow_add,Nat.mod_mul,add_comm]

/-- The quotient `(2^(w*n)-1)/(2^w-1)` has a one in every limb. -/
theorem ones_limbs {w : ℕ} (pos : 0 < w) (n : ℕ) : (2^(w*n)-1)/(2^w-1) = dig w n fun _ ↦ 1 := by
  have two : 2 ≤ 2^w := (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by norm_num) pos)
  rw [pow_mul,← Nat.geomSum_eq two n,dig]
  exact sum_congr rfl fun k _ ↦ by rw [one_mul,pow_mul]

end Domino.Motif.Eight.Arith.Pack
