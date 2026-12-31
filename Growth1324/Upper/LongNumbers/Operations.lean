module

public import Growth1324.Upper.LongNumbers.Fields
import Mathlib.Data.Nat.Bitwise

/-! # Long numbers

A long number is a vector of fields with `w` bits each. This file proves the six statements of `Fields`: sums and scalar
products, all products of two vectors at once, selection by whole fields, rounding down, moving up, and comparison by
guard bits. -/

@[expose] public section
open Finset
open scoped Classical

namespace Growth1324.Upper

variable {w n : ℕ}

theorem fields_congr {f g : ℕ → ℕ} (h : ∀ k < n, f k = g k) : fields w f n = fields w g n :=
  sum_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]

theorem fields_zero (w n : ℕ) : fields w (fun _ => 0) n = 0 := by simp [fields]

theorem fields_cons (w : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    fields w f (n + 1) = f 0 + 2 ^ w * fields w (fun k => f (k + 1)) n := by
  simp only [fields]
  rw [sum_range_succ', mul_sum, Nat.add_comm]
  congr 1
  · simp
  · exact sum_congr rfl fun k _ => by rw [Nat.mul_add, Nat.mul_one, pow_add]; ring

theorem fields_add (w n : ℕ) (f g : ℕ → ℕ) :
    fields w f n + fields w g n = fields w (fun k => f k + g k) n := by
  simp only [fields, add_mul, sum_add_distrib]

theorem fields_mul (w n a : ℕ) (f : ℕ → ℕ) : a * fields w f n = fields w (fun k => a * f k) n := by
  simp only [fields, mul_sum, mul_assoc]

theorem fields_split (w : ℕ) (f : ℕ → ℕ) (d n : ℕ) :
    fields w f (d + n) = fields w f d + 2 ^ (w * d) * fields w (fun k => f (d + k)) n := by
  simp only [fields]
  rw [sum_range_add, mul_sum]
  congr 1
  exact sum_congr rfl fun k _ => by rw [Nat.mul_add, pow_add]; ring

theorem fields_lt {f : ℕ → ℕ} (h : ∀ k < n, f k < 2 ^ w) : fields w f n < 2 ^ (w * n) := by
  induction n generalizing f with
  | zero => simp [fields]
  | succ n ih =>
    rw [fields_cons, Nat.mul_succ, Nat.add_comm (w * n), pow_add]
    have tail := Nat.mul_le_mul_left (2 ^ w) (Nat.succ_le_of_lt (ih fun k hk => h (k + 1) (by omega)))
    rw [Nat.mul_succ] at tail
    have := h 0 (by omega)
    omega

/-- Fields past the end may be added if they are zero. -/
theorem fields_extend {f : ℕ → ℕ} (d : ℕ) (h : ∀ k, n ≤ k → k < n + d → f k = 0) :
    fields w f (n + d) = fields w f n := by
  rw [fields_split, fields_congr (g := fun _ => 0) fun k hk => h (n + k) (by omega) (by omega), fields_zero]
  simp

theorem fields_inj {f g : ℕ → ℕ} (hf : ∀ k < n, f k < 2 ^ w) (hg : ∀ k < n, g k < 2 ^ w)
    (e : fields w f n = fields w g n) : ∀ k < n, f k = g k := by
  induction n generalizing f g with
  | zero => intro k hk; omega
  | succ n ih =>
    rw [fields_cons, fields_cons] at e
    have low := congrArg (· % 2 ^ w) e
    have high := congrArg (· / 2 ^ w) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 (by omega)), Nat.mod_eq_of_lt (hg 0 (by omega))] at low
    simp only [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt (hf 0 (by omega)),
      Nat.div_eq_of_lt (hg 0 (by omega)), Nat.zero_add] at high
    intro k hk
    cases k with
    | zero => exact low
    | succ k => exact ih (fun k hk => hf (k + 1) (by omega)) (fun k hk => hg (k + 1) (by omega)) high k (by omega)

/-- The lowest field of a bitwise and, and the rest. -/
theorem and_cons (N : ℕ) {m : ℕ} (h : m < 2 ^ w) (M : ℕ) :
    N &&& (m + 2 ^ w * M) = (N % 2 ^ w &&& m) + 2 ^ w * (N / 2 ^ w &&& M) := by
  have e := Nat.mod_add_div (N &&& (m + 2 ^ w * M)) (2 ^ w)
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt h, Nat.zero_add] at e
  exact e.symm

theorem fields_and {f g : ℕ → ℕ} (hf : ∀ k < n, f k < 2 ^ w) (hg : ∀ k < n, g k < 2 ^ w) :
    fields w f n &&& fields w g n = fields w (fun k => f k &&& g k) n := by
  induction n generalizing f g with
  | zero => simp [fields]
  | succ n ih =>
    rw [fields_cons, fields_cons, fields_cons, and_cons _ (hg 0 (by omega)), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hf 0 (by omega)), Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
      Nat.div_eq_of_lt (hf 0 (by omega)), Nat.zero_add,
      ih (fun k hk => hf (k + 1) (by omega)) (fun k hk => hg (k + 1) (by omega))]

theorem fields_xor {f g : ℕ → ℕ} (hf : ∀ k < n, f k < 2 ^ w) (hg : ∀ k < n, g k < 2 ^ w) :
    fields w f n ^^^ fields w g n = fields w (fun k => f k ^^^ g k) n := by
  induction n generalizing f g with
  | zero => simp [fields]
  | succ n ih =>
    have e := Nat.mod_add_div (fields w f (n + 1) ^^^ fields w g (n + 1)) (2 ^ w)
    rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow] at e
    rw [← e, fields_cons, fields_cons, fields_cons]
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 (by omega)), Nat.mod_eq_of_lt (hg 0 (by omega)),
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt (hf 0 (by omega)),
      Nat.div_eq_of_lt (hg 0 (by omega)), Nat.zero_add]
    rw [ih (fun k hk => hf (k + 1) (by omega)) (fun k hk => hg (k + 1) (by omega))]

/-- A shift down by `e` bits inside every field, if the mask has room for it. -/
theorem fields_shift_and {f m : ℕ → ℕ} (e : ℕ) (hf : ∀ k < n, f k < 2 ^ w) (hm : ∀ k < n, m k * 2 ^ e < 2 ^ w) :
    (fields w f n >>> e) &&& fields w m n = fields w (fun k => (f k >>> e) &&& m k) n := by
  by_cases he : e ≤ w
  · have pw : 2 ^ w = 2 ^ e * 2 ^ (w - e) := by rw [← pow_add, Nat.add_sub_cancel' he]
    induction n generalizing f m with
    | zero => simp [fields]
    | succ n ih =>
      have small : m 0 < 2 ^ (w - e) := by
        have := hm 0 (by omega)
        rw [pw, Nat.mul_comm] at this
        exact Nat.lt_of_mul_lt_mul_left this
      have small' : m 0 < 2 ^ w := small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le w e))
      have low : ((f 0 + 2 ^ w * fields w (fun k => f (k + 1)) n) >>> e) % 2 ^ w &&& m 0 = (f 0 >>> e) &&& m 0 := by
        have cut : ∀ x, x &&& m 0 = x % 2 ^ (w - e) &&& m 0 := fun x => by
          conv_lhs => rw [← Nat.mod_eq_of_lt (Nat.and_lt_two_pow x small), Nat.and_mod_two_pow, Nat.mod_eq_of_lt small]
        rw [cut, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.sub_le w e)), Nat.shiftRight_eq_div_pow, pw,
          Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos e), Nat.add_mul_mod_self_left, ← cut,
          ← Nat.shiftRight_eq_div_pow]
      have high : ((f 0 + 2 ^ w * fields w (fun k => f (k + 1)) n) >>> e) / 2 ^ w =
          fields w (fun k => f (k + 1)) n >>> e := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ e),
          ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
          Nat.div_eq_of_lt (hf 0 (by omega)), Nat.zero_add]
      rw [fields_cons, fields_cons, fields_cons, and_cons _ small', low, high,
        ih (fun k hk => hf (k + 1) (by omega)) (fun k hk => hm (k + 1) (by omega))]
  · have zero : ∀ k < n, m k = 0 := fun k hk => by
      by_contra h
      have a := hm k hk
      have b := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_lt (Nat.lt_of_not_le he))
      have c := Nat.le_mul_of_pos_left (2 ^ e) (Nat.pos_of_ne_zero h)
      omega
    rw [fields_congr zero, fields_zero, Nat.and_zero, fields_congr (g := fun _ => 0) fun k hk => by
      rw [zero k hk, Nat.and_zero], fields_zero]

/-! ## The six statements -/

theorem fields_linear : FieldsLinear := fun w n a f g => ⟨fields_add w n f g, fields_mul w n a f⟩

theorem pair_product : PairProduct := by
  intro w m n f g hn
  induction m with
  | zero => simp [fields]
  | succ m ih =>
    have e : fields (w * n) f (m + 1) = fields (w * n) f m + f m * 2 ^ (w * n * m) := sum_range_succ _ _
    rw [e, add_mul, ih, Nat.succ_mul, fields_split]
    congr 1
    simp only [fields, mul_sum]
    refine sum_congr rfl fun b hb => ?_
    have hb := mem_range.1 hb
    have quot : (m * n + b) / n = m := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero]
    have rem : (m * n + b) % n = b := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    rw [quot, rem, show w * (m * n) = w * n * m by ring]
    ring

theorem select_fields : Select := by
  intro w n f P hf
  have pos := Nat.two_pow_pos w
  rw [fields_and hf fun k _ => by split <;> omega]
  refine fields_congr fun k hk => ?_
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hf k hk)]
  · exact Nat.and_zero _

theorem round_down : RoundDown := by
  intro w d n f _ hd hf
  have pw : 2 ^ w = 2 ^ (w - d) * 2 ^ d := by rw [← pow_add, Nat.sub_add_cancel hd]
  have room : (2 ^ (w - d) - 1) * 2 ^ d < 2 ^ w := by
    rw [pw]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) one_pos) (Nat.two_pow_pos d)
  rw [fields_shift_and d hf fun _ _ => room]
  refine fields_congr fun k hk => ?_
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← pw]; exact hf k hk)

theorem move_fields : Move := by
  intro w n d f
  rw [Nat.add_comm n d, fields_split, fields_congr (n := d) (g := fun _ => 0) fun k hk => ite_eq_left hk, fields_zero,
    Nat.zero_add, Nat.shiftLeft_eq, Nat.mul_comm]
  congr 1
  refine fields_congr fun k _ => ?_
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem compare_fields : Compare := by
  intro w n b f g hb small
  have room : 2 ^ b * 2 ≤ 2 ^ w := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hb
  have pos := Nat.two_pow_pos b
  have diff : fields w g n + fields w (fun _ => 2 ^ b) n - fields w f n = fields w (fun k => g k + 2 ^ b - f k) n := by
    rw [fields_add]
    refine Nat.sub_eq_of_eq_add ?_
    rw [fields_add]
    refine fields_congr fun k hk => ?_
    have := small k hk
    omega
  have guard : ∀ k < n, ((g k + 2 ^ b - f k) &&& 2 ^ b = 2 ^ b ↔ f k ≤ g k) := fun k hk => by
    have := small k hk
    rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : f k ≤ g k
    · have q : (g k + 2 ^ b - f k) / 2 ^ b = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      simp [q, h]
    · have q : (g k + 2 ^ b - f k) / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
      simp only [q, h, iff_false]
      have := pos.ne
      simpa using this
  rw [diff, fields_and (fun k hk => by have := small k hk; omega) fun _ _ => by omega]
  constructor
  · intro e k hk
    refine (guard k hk).1 (fields_inj (w := w) (fun k hk => ?_) (fun _ _ => by omega) e k hk)
    exact Nat.and_lt_two_pow _ (by omega)
  · exact fun h => fields_congr fun k hk => (guard k hk).2 (h k hk)

end Growth1324.Upper
