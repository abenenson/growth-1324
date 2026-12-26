module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Growth1324.Lower.Finite.Prices.Packing.SharedPages
public import Growth1324.Lower.Finite.Pages.Shards.StoredShard

/-! # Arithmetic on packed words

When all `f i < 2^w` for `i < n`, `pack w n f` has these values in its `n` lanes. Operations on the whole
number include sums, scalar products and field extraction. `LaneArithmetic.lean` covers comparisons, the minimum and maximum
of two, and the exact quotient by a number that all lanes share.

For `0 < u`, the reciprocal `recip k c u` is a little more than `2^k*c/u`, and `divide_exact` shows
that the product with it, shifted back, is the rounded-down quotient itself wherever `x*u < 2^k`. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes

/-! ## Words of lanes -/

/-- `n` lanes of `w` bits. -/
def pack (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0+2^w*pack w n fun i ↦ f (i+1)

variable {w n : ℕ} {f g : ℕ → ℕ}

theorem pack_congr (h : ∀ i < n, f i = g i) : pack w n f = pack w n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [pack,pack,h 0 n.succ_pos,ih fun i hi ↦ h (i+1) (Nat.succ_lt_succ hi)]

theorem pack_add : pack w n (fun i ↦ f i+g i) = pack w n f+pack w n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,pack,ih (f := fun i ↦ f (i+1)) (g := fun i ↦ g (i+1))]
    ring

theorem pack_mul (c : ℕ) : pack w n (fun i ↦ f i*c) = pack w n f*c := by
  induction n generalizing f with
  | zero => exact (Nat.zero_mul c).symm
  | succ n ih =>
    rw [pack,pack,ih (f := fun i ↦ f (i+1))]
    ring

theorem pack_sub (h : ∀ i < n, g i ≤ f i) : pack w n (fun i ↦ f i-g i) = pack w n f-pack w n g := by
  have e : pack w n f = pack w n (fun i ↦ f i-g i)+pack w n g := by
    rw [← pack_add]
    exact pack_congr fun i hi ↦ (Nat.sub_add_cancel (h i hi)).symm
  omega

theorem pack_lt (h : ∀ i < n, f i < 2^w) : pack w n f < 2^(w*n) := by
  induction n generalizing f with
  | zero => exact Nat.two_pow_pos _
  | succ n ih =>
    have a := h 0 n.succ_pos
    have b := ih (f := fun i ↦ f (i+1)) fun i hi ↦ h (i+1) (Nat.succ_lt_succ hi)
    rw [pack,show w*(n+1) = w+w*n by ring,pow_add]
    calc _ < 2^w+2^w*pack w n (fun i ↦ f (i+1)) := Nat.add_lt_add_right a _
      _ = 2^w*(pack w n (fun i ↦ f (i+1))+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ b

/-- The number in lane `i`. -/
def lane (w x i : ℕ) : ℕ := x / 2^(w*i) % 2^w

theorem lane_pack (h : ∀ i < n, f i < 2^w) {i : ℕ} (hi : i < n) : lane w (pack w n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have a := h 0 n.succ_pos
    cases i with
    | zero => rw [lane,pack,Nat.mul_zero,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a]
    | succ i =>
      rw [lane,pack,show w*(i+1) = w+w*i by ring,pow_add,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),Nat.div_eq_of_lt a,Nat.zero_add]
      exact ih (f := fun i ↦ f (i+1)) (fun i hi ↦ h (i+1) (Nat.succ_lt_succ hi)) (Nat.lt_of_succ_lt_succ hi)

theorem pack_lane {x : ℕ} (h : x < 2^(w*n)) : pack w n (lane w x) = x := by
  induction n generalizing x with
  | zero => exact (Nat.lt_one_iff.mp (by simpa using h)).symm
  | succ n ih =>
    have q : x/2^w < 2^(w*n) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w),← pow_add]
      exact h
    have e : (fun i ↦ lane w x (i+1)) = lane w (x/2^w) := by
      funext i
      rw [lane,lane,show w*(i+1) = w+w*i by ring,pow_add,Nat.div_div_eq_div_mul]
    rw [pack,e,ih q,lane,Nat.mul_zero,pow_zero,Nat.div_one,Nat.mod_add_div]

theorem lane_lt (x i : ℕ) : lane w x i < 2^w := Nat.mod_lt _ (Nat.two_pow_pos w)

theorem pack_inj (hf : ∀ i < n, f i < 2^w) (hg : ∀ i < n, g i < 2^w) (e : pack w n f = pack w n g) :
    ∀ i < n, f i = g i := fun i hi ↦ by rw [← lane_pack hf hi,e,lane_pack hg hi]

/-! ## Bits -/

private theorem and_step {a b P Q : ℕ} (ha : a < 2^w) (hb : b < 2^w) :
    (a+2^w*P) &&& (b+2^w*Q) = (a &&& b)+2^w*(P &&& Q) := by
  refine Nat.eq_of_testBit_eq fun j ↦ ?_
  have c : a &&& b < 2^w := Nat.and_lt_two_pow _ hb
  rw [Nat.add_comm a,Nat.add_comm b,Nat.add_comm (a &&& b),Nat.testBit_and,Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hb,Nat.testBit_two_pow_mul_add _ c]
  split <;> rw [Nat.testBit_and]

theorem pack_and (hf : ∀ i < n, f i < 2^w) (hg : ∀ i < n, g i < 2^w) :
    pack w n f &&& pack w n g = pack w n fun i ↦ f i &&& g i := by
  induction n generalizing f g with
  | zero => exact Nat.zero_and _
  | succ n ih =>
    rw [pack,pack,pack,and_step (hf 0 n.succ_pos) (hg 0 n.succ_pos),
      ih (f := fun i ↦ f (i+1)) (g := fun i ↦ g (i+1)) (fun i hi ↦ hf (i+1) (Nat.succ_lt_succ hi))
        fun i hi ↦ hg (i+1) (Nat.succ_lt_succ hi)]

/-- `m` ones at the start of each lane. -/
theorem pack_field {s m : ℕ} (hm : s+m ≤ w) (hf : ∀ i < n, f i < 2^w) :
    (pack w n f >>> s) &&& pack w n (fun _ ↦ 2^m-1) = pack w n fun i ↦ f i/2^s%2^m := by
  induction n generalizing f with
  | zero => exact Nat.and_zero _
  | succ n ih =>
    have a := hf 0 n.succ_pos
    have one : 2^m-1 < 2^w :=
      (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos).trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have small : f 0/2^s%2^m < 2^w := (Nat.mod_lt _ (Nat.two_pow_pos m)).trans_le
      (Nat.pow_le_pow_right Nat.two_pos (by omega))
    rw [pack,pack,pack,← ih (f := fun i ↦ f (i+1)) fun i hi ↦ hf (i+1) (Nat.succ_lt_succ hi)]
    refine Nat.eq_of_testBit_eq fun j ↦ ?_
    rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_comm (f 0),Nat.testBit_two_pow_mul_add _ a,
      Nat.add_comm (2^m-1),Nat.testBit_two_pow_mul_add _ one,Nat.add_comm (f 0/2^s%2^m),
      Nat.testBit_two_pow_mul_add _ small,Nat.testBit_two_pow_sub_one]
    by_cases c : j < w
    · rw [ite_eq_left c,ite_eq_left c,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
      by_cases d : j < m
      · rw [ite_eq_left (by omega),Nat.add_comm j s,Bool.and_comm]
      · simp [d]
    rw [ite_eq_right (by omega),ite_eq_right c,ite_eq_right c,Nat.testBit_and,Nat.testBit_shiftRight,show s+j-w = s+(j-w) by omega]

/-! ## Quotients -/

/-- A little more than `2^k*c/u`. -/
def recip (k c u : ℕ) : ℕ := Nat.succ (Nat.div (Nat.mul (2^k) c) u)

/-- **The product with the reciprocal gives the exact quotient.** -/
theorem divide_exact {k c u x : ℕ} (hu : 0 < u) (h : x*u < 2^k) : x*recip k c u/2^k = x*c/u := by
  have pos := Nat.two_pow_pos k
  have low : 2^k*c < recip k c u*u := by
    rw [Nat.mul_comm _ u]
    exact Nat.lt_mul_div_succ _ hu
  have high : recip k c u*u ≤ 2^k*c+u := by
    change (2^k*c/u+1)*u ≤ _
    have := Nat.div_mul_le_self (2^k*c) u
    nlinarith
  refine Nat.div_eq_of_lt_le ?_ ?_
  · have a := Nat.div_mul_le_self (x*c) u
    refine Nat.le_of_mul_le_mul_right (c := u) ?_ hu
    calc x*c/u*2^k*u = x*c/u*u*2^k := by ring
      _ ≤ x*c*2^k := Nat.mul_le_mul_right _ a
      _ = x*(2^k*c) := by ring
      _ ≤ x*(recip k c u*u) := Nat.mul_le_mul_left _ low.le
      _ = x*recip k c u*u := by ring
  · have a : x*c+1 ≤ (x*c/u+1)*u := by
      rw [Nat.mul_comm _ u]
      exact Nat.lt_mul_div_succ _ hu
    refine Nat.lt_of_mul_lt_mul_right (a := u) ?_
    calc x*recip k c u*u = x*(recip k c u*u) := by ring
      _ ≤ x*(2^k*c+u) := Nat.mul_le_mul_left _ high
      _ = 2^k*(x*c)+x*u := by ring
      _ < 2^k*(x*c)+2^k := Nat.add_lt_add_left h _
      _ = 2^k*(x*c+1) := by ring
      _ ≤ 2^k*((x*c/u+1)*u) := Nat.mul_le_mul_left _ a
      _ = (x*c/u+1)*2^k*u := by ring

theorem recip_le {k c u e : ℕ} (h : c ≤ 2^e*u) : recip k c u ≤ 2^(k+e)+1 := by
  refine Nat.succ_le_succ (Nat.div_le_of_le_mul ?_)
  calc 2^k*c ≤ 2^k*(2^e*u) := Nat.mul_le_mul_left _ h
    _ = u*2^(k+e) := by rw [pow_add]; ring

/-! ## Pairs of lanes -/

/-- Two lanes are one lane of twice the width. -/
theorem pack_pair : pack w (2*n) f = pack (2*w) n fun i ↦ f (2*i)+2^w*f (2*i+1) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring,pack,pack,ih,pack,show 2*w = w+w by ring,pow_add]
    change f 0+2^w*(f 1+2^w*pack (w+w) n fun i ↦ f (2*i+1+1)+2^w*f (2*i+1+1+1)) =
      f 0+2^w*f 1+2^w*2^w*pack (w+w) n fun i ↦ f (2*i+1+1)+2^w*f (2*i+1+1+1)
    ring

end Domino.Motif.Bind.Rule.Lanes
