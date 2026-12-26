module

public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.Limbs

/-! # Masks, shifts and complements act on every limb

All widths are variables. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Finset

theorem dig_bit {w n : ℕ} (pos : 0 < w) {f : ℕ → ℕ} (h : ∀ k < n, f k < 2^w) (i : ℕ) :
    (dig w n f).testBit i = (decide (i < w*n) && (f (i/w)).testBit (i%w)) := by
  induction n with
  | zero => simp [dig]
  | succ n ih =>
    rw [dig_succ,Nat.testBit_two_pow_mul_add _ (dig_lt fun k hk ↦ h k (by omega))]
    have e : w*(n+1) = w*n+w := by ring
    by_cases l : i < w*n
    · have l' : i < w*(n+1) := by omega
      simp [ih fun k hk ↦ h k (by omega),l,l']
    simp only [l,ite_false]
    by_cases u : i < w*(n+1)
    · have q : i/w = n := by
        have s : i = w*n+(i-w*n) := by omega
        rw [s,Nat.mul_add_div pos,Nat.div_eq_of_lt (by omega),add_zero]
      have r : i%w = i-w*n := by
        have t := Nat.div_add_mod i w
        rw [q] at t
        omega
      simp [u,q,r]
    · have z : (f n).testBit (i-w*n) = false :=
        Nat.testBit_lt_two_pow ((h n (by omega)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [u,z]

theorem div_limb {w n i : ℕ} (pos : 0 < w) : i/w < n ↔ i < w*n := by
  rw [Nat.div_lt_iff_lt_mul pos,mul_comm]

theorem split_add {w b i : ℕ} (h : i%w+b < w) : (b+i)/w = i/w ∧ (b+i)%w = b+i%w := by
  have pos : 0 < w := by omega
  have t := Nat.div_add_mod i w
  have e : b+i = (b+i%w)+w*(i/w) := by omega
  constructor
  · rw [e,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (by omega),zero_add]
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

/-- Shift and mask divide every limb. `u` is the number of bits that stay. -/
theorem dig_down {w n b u : ℕ} (hu : w = u+b) (up : 0 < u) {f : ℕ → ℕ} (h : ∀ k < n, f k < 2^w) :
    (dig w n f >>> b) &&& (dig w n fun _ ↦ 2^u-1) = dig w n fun k ↦ f k/2^b := by
  have pos : 0 < w := by omega
  have m : ∀ k < n, (fun _ : ℕ ↦ 2^u-1) k < 2^w := fun _ _ ↦
    (Nat.sub_lt (Nat.two_pow_pos u) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have q : ∀ k < n, (fun k ↦ f k/2^b) k < 2^w := fun k hk ↦ (Nat.div_le_self _ _).trans_lt (h k hk)
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_and,Nat.testBit_shiftRight,dig_bit pos h,dig_bit pos m,dig_bit pos q,
    Nat.testBit_two_pow_sub_one,Nat.testBit_div_two_pow]
  by_cases l : i%w < u
  · obtain ⟨d,r⟩ := split_add (w := w) (b := b) (i := i) (by omega)
    rw [d,r,Nat.add_comm b (i%w)]
    have e : (b+i < w*n) ↔ i < w*n := by
      rw [← div_limb pos,← div_limb pos,d]
    by_cases k : i < w*n <;> simp [k,e,l]
  · by_cases k : i < w*n
    · have z : (f (i/w)).testBit (i%w+b) = false := by
        have lt : i/w < n := (div_limb pos).mpr k
        exact Nat.testBit_lt_two_pow ((h _ lt).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [l,z]
    simp [k]

/-- An empty overlap with the high mask bounds every limb. -/
theorem dig_room {w n h : ℕ} (hh : h ≤ w) (pos : 0 < w) {f g : ℕ → ℕ} (hf : ∀ k < n, f k < 2^w)
    (hg : ∀ k < n, g k < 2^w)
    (z : (dig w n g ||| dig w n f) &&& (dig w n fun _ ↦ 2^w-2^h) = 0) :
    ∀ k < n, f k < 2^h ∧ g k < 2^h := by
  intro k hk
  have m : ∀ k < n, (fun _ : ℕ ↦ 2^w-2^h) k < 2^w := fun _ _ ↦
    Nat.sub_lt (Nat.two_pow_pos w) (Nat.two_pow_pos h)
  have key (j : ℕ) (hj : h ≤ j) (jw : j < w) : (f k).testBit j = false ∧ (g k).testBit j = false := by
    have t := congrArg (fun x ↦ x.testBit (w*k+j)) z
    have lt : w*k+j < w*n := by
      calc w*k+j < w*k+w := by omega
        _ = w*(k+1) := by ring
        _ ≤ w*n := Nat.mul_le_mul_left _ hk
    have d : (w*k+j)/w = k := by
      rw [Nat.mul_add_div pos,Nat.div_eq_of_lt jw,add_zero]
    have r : (w*k+j)%w = j := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt jw]
    have e : 2^w-2^h = 2^h*(2^(w-h)-1) := by
      rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_cancel' hh]
    have hm : (2^w-2^h).testBit j = true := by
      rw [e,Nat.testBit_two_pow_mul,Nat.testBit_two_pow_sub_one]
      simp [hj]
      omega
    simp only [Nat.testBit_and,Nat.testBit_or,dig_bit pos hf,dig_bit pos hg,dig_bit pos m,d,r,lt,hm,
      decide_true,Bool.true_and,Bool.and_true,Nat.zero_testBit,Bool.or_eq_false_iff] at t
    exact ⟨t.2,t.1⟩
  have big (x : ℕ) (hx : x < 2^w) (hb : ∀ j, h ≤ j → j < w → x.testBit j = false) : x < 2^h := by
    refine Nat.lt_pow_two_of_testBit x fun j hj ↦ ?_
    by_cases jw : j < w
    · exact hb j hj jw
    exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  exact ⟨big _ (hf k hk) fun j a b ↦ (key j a b).1,big _ (hg k hk) fun j a b ↦ (key j a b).2⟩

theorem dig_xor {w n : ℕ} (pos : 0 < w) {f g : ℕ → ℕ} (hf : ∀ k < n, f k < 2^w) (hg : ∀ k < n, g k < 2^w) :
    dig w n f ^^^ dig w n g = dig w n fun k ↦ f k ^^^ g k := by
  have h : ∀ k < n, (fun k ↦ f k ^^^ g k) k < 2^w := fun k hk ↦ Nat.xor_lt_two_pow (hf k hk) (hg k hk)
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_xor,dig_bit pos hf,dig_bit pos hg,dig_bit pos h,Nat.testBit_xor]
  by_cases l : i < w*n <;> simp [l]

/-- The complement of a limb. -/
theorem flip_limb {w d : ℕ} (h : d < 2^w) : d ^^^ (2^w-1) = 2^w-1-d := by
  have e : 2^w-1-d = 2^w-(d+1) := by omega
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [e,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_succ h]
  by_cases l : i < w
  · simp [l]
  have z : d.testBit i = false :=
    Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  simp [l,z]

end Domino.Motif.Eight.Arith.Pack
