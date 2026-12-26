import Growth1324.Upper.Rounding.Packed.Blocks
import Mathlib.Data.Nat.Bitwise
import Growth1324.Upper.Check.Payments.Labels.LabelJoin

namespace PayPack
open Packed

theorem topBit {t d : ℕ} (hd : d < 2^(t+1)) :
    d &&& 2^t = 2^t ↔ 2^t ≤ d := by
  constructor
  · intro eq
    exact eq ▸ (Nat.and_le_left (n := d) (m := 2^t))
  intro ge
  rw [Nat.and_two_pow,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ge hd]
  exact one_mul _

theorem splitEq {s a b x y : ℕ} (ha : a < 2^s) (hb : b < 2^s) :
    a + 2^s*x = b + 2^s*y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    have z := congrArg (· % 2^s) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at z
    subst b
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) (Nat.add_left_cancel h)⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem maskDigits (t n : ℕ) (f : ℕ → ℕ) (h : ∀ i, i < n → f i < 2^(t+1)) :
    digits (t+1) n f &&& digits (t+1) n (fun _ => 2^t) =
      digits (t+1) n (fun _ => 2^t) ↔ ∀ i, i < n → 2^t ≤ f i := by
  induction n generalizing f with
  | zero => simp [digits]
  | succ n ih =>
    have a := h 0 (by omega)
    have b : 2^t < 2^(t+1) := by rw [pow_succ]; have := Nat.two_pow_pos t; omega
    rw [digits,digits,split_and a b,splitEq (Nat.and_le_left.trans_lt a) b,topBit a,
      ih (fun i => f (i+1)) (fun i hi => h _ (by omega))]
    constructor
    · rintro ⟨head,tail⟩ (_|i) hi
      · exact head
      exact tail i (by omega)
    exact fun all => ⟨all _ (by omega),fun i hi => all _ (by omega)⟩

/-- t counts the bits below the sign bit. The mask is a checked whole word. -/
def sign (p m : ℤ) := decide ((p + m).toNat &&& m.toNat = m.toNat)

theorem signIff {t n : ℕ} {p m : ℤ} {f : Packed.Vec}
    (hp : p = pack (t+1) n f) (hm : m = pack (t+1) n (fun _ => base t))
    (guard : ∀ i, i < n → |f i| < base t) :
    0 ≤ p + m ∧ (sign p m = true ↔ ∀ i, i < n → 0 ≤ f i) := by
  have fit : Fits (t+1) n (fun i => f i + base t) := by
    intro i hi
    have g := abs_lt.mp (guard i hi)
    dsimp only
    unfold base at *
    rw [Nat.pow_succ,Int.natCast_mul]
    omega
  have bound (i : ℕ) (hi : i < n) : (f i + base t).toNat < 2^(t+1) := by
    have h := (fit i hi).2
    have := Nat.two_pow_pos (t+1)
    dsimp only at h
    unfold base at *
    omega
  have eq : p + m = (digits (t+1) n (fun i => (f i + base t).toNat) : ℤ) := by
    rw [hp,hm,← pack_add,fits_cast fit]
  have mask : m = (digits (t+1) n (fun _ => 2^t) : ℤ) := by rw [hm,cast_digits]
  refine ⟨eq.symm ▸ Int.natCast_nonneg _,?_⟩
  rw [sign,decide_eq_true_eq,eq,mask,Int.toNat_natCast,Int.toNat_natCast,maskDigits t n _ bound]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have := Nat.two_pow_pos t
  unfold base
  omega

end PayPack
