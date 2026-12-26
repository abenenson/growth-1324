module

public import Growth1324.Lower.Finite.Pages.Shards.ShardFacts
public import Growth1324.Lower.Finite.Pages.Tiers.CrossProducts

/-! # The precise test in the shard reader

`Tier.precise` replaces the rounded exponential in the lane test. It reads two
entries of one certified bank and compares cross products at orders one, three
and five. A lane that fails it falls back to the present test. The same test
is used in `pricesSharp`, a variant of `Offer.prices`. The theorem `pricesSharp_paid`
requires a bank check to deduce `PricesPaid` from acceptance.
-/
@[expose] public section
namespace Domino.Shard
open Domino.Matched Domino.Tier

/-- Shift by `32 * 10^16` and clamp negative results to zero, the lower endpoint. -/
def seat (z : ℤ) : ℕ := Int.toNat (Int.add z (Int.ofNat 320000000000000000))

/-- The precise comparison alone. A debit above the credit is refused before subtraction. -/
def sharpCore (w : Wide) (r q s : ℕ) (z : ℤ) : Bool :=
  force q fun q ↦ force s fun s ↦ force (seat z) fun u ↦
    Nat.ble q s && precise w (s-q) (r*tick) u

def sharpTest (w : Wide) : Test := fun r q s z ↦ sharpCore w r q s z || oldTest r q s z

theorem tick_eq : D = tick := by simp only [D, tick, Nat.reducePow]

theorem seat_shift (z : ℤ) (m : ℕ) : z + (m:ℤ) ≤ ((Int.toNat (Int.add z (Int.ofNat m)) : ℕ):ℤ) :=
  Int.self_le_toNat (z + (m:ℤ))

theorem shift_step {z s t c : ℝ} (ht : 0 < t) (hc : c = 32*t) (h : z + c ≤ s) :
    z/t ≤ s/t - 32 := by
  subst hc
  have k := div_le_div_of_nonneg_right h ht.le
  rw [add_div, mul_div_cancel_right₀ _ ht.ne'] at k
  linarith

theorem seat_ge (z : ℤ) : (z:ℝ)/tick ≤ (seat z:ℝ)/tick - 32 := by
  have h : z + ((320000000000000000:ℕ):ℤ) ≤ ((seat z:ℕ):ℤ) := by
    rw [seat]
    exact seat_shift z _
  have r : (z:ℝ) + ((320000000000000000:ℕ):ℝ) ≤ (seat z:ℝ) := by exact_mod_cast h
  exact shift_step tick_pos (by norm_num [tick]) r

theorem core_step {x y q s : ℝ} (m : x ≤ y) (h : y ≤ s - q) : x + q ≤ s := by linarith

theorem core_paid {w : Wide} (hw : w.Above) {r q s : ℕ} {z : ℤ}
    (ok : sharpCore w r q s z = true) : Paid r q s z := by
  simp only [sharpCore, force_eq, Bool.and_eq_true, Nat.ble_eq] at ok
  have h := precise_sound hw ok.2
  rw [Nat.cast_sub ok.1, Nat.cast_mul] at h
  have m := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (seat_ge z))
    (mul_nonneg (Nat.cast_nonneg r) tick_pos.le : (0:ℝ) ≤ (r:ℝ)*tick)
  unfold Paid
  rw [tick_eq]
  exact core_step m h

theorem sharp_paid {w : Wide} (hw : w.Above) {r q s : ℕ} {z : ℤ}
    (ok : sharpTest w r q s z = true) : Paid r q s z := by
  simp only [sharpTest, Bool.or_eq_true] at ok
  exact ok.elim (core_paid hw) old_paid

/-- Typed client. The bank check is a premise of its own. -/
theorem sharp_sound {w : Wide} {l : Ladder} (bank : w.check l = true) {s : Shard} {n : ℕ}
    (ok : s.check n (sharpTest w) = true) : ShardPaid s n :=
  check_sound (sharp_paid (Wide.above bank)) ok

/-! ## The reader in use -/

section Offer
open Axes
variable (o : Offer) (a : Axes) (cache : View) (mode : ℕ) (w : Wide)

def enoughSharp (i j : ℕ) : Bool :=
  sharpCore w (rateOf o a i j) (debitOf o a cache mode i j) (creditOf o a cache mode i j)
    (o.score i j) ||
  (Nat.ble (o.score i j).natAbs (32*D) && o.enough a cache mode i j)

def emptySharp : Bool :=
  sharpCore w (o.budget 0 * o.budget 0) 0 (emptyCredit o a) (o.score 0 0) ||
  (Nat.ble (o.score 0 0).natAbs (32*D) && o.empty a)

/-- `Offer.prices` with the precise test first. -/
def pricesSharp : Bool :=
  every a.w fun i ↦ every (i+1) fun j ↦
    if i == 0 then emptySharp o a w else enoughSharp o a cache mode w i j

variable {w}

theorem sharp_lane (ok : pricesSharp o a cache mode w = true) {i j : ℕ} (hi : i < a.w)
    (hj : j ≤ i) :
    (if i == 0 then emptySharp o a w else enoughSharp o a cache mode w i j) = true := by
  simp only [pricesSharp, every, List.all_eq_true, List.mem_range] at ok
  exact ok i hi j (Nat.lt_succ_of_le hj)

/-- The wired reader proves the same table as `prices_paid`. -/
theorem pricesSharp_paid {l : Ladder} (bank : w.check l = true)
    (ok : pricesSharp o a cache mode w = true) : PricesPaid o a cache mode := by
  have hw := Wide.above bank
  intro i hi j hj
  by_cases z : i = 0
  · rw [ite_eq_left z]
    have h := sharp_lane o a cache mode ok (Nat.lt_of_le_of_lt (Nat.zero_le i) hi) (Nat.le_refl 0)
    simp only [beq_self_eq_true, ↓reduceIte, emptySharp, Bool.or_eq_true, Bool.and_eq_true,
      Nat.ble_eq] at h
    rcases h with c | ⟨m, e⟩
    · exact core_paid hw c
    · exact paid_of_le m ((empty_iff o a).mp e)
  · rw [ite_eq_right z]
    have h := sharp_lane o a cache mode ok hi hj
    simp only [beq_iff_eq, z, ↓reduceIte, enoughSharp, Bool.or_eq_true, Bool.and_eq_true,
      Nat.ble_eq] at h
    rcases h with c | ⟨m, e⟩
    · exact core_paid hw c
    · exact paid_of_le m ((enough_iff o a cache mode i j).mp e)

/-- Every table that the present reader accepts is accepted by the wired one. -/
theorem pricesSharp_of_prices (ok : o.prices a cache mode = true) :
    pricesSharp o a cache mode w = true := by
  simp only [pricesSharp, every, List.all_eq_true, List.mem_range]
  intro i hi j hj
  by_cases z : i = 0
  · have h := prices_zero o a cache mode ok (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
    simp only [beq_iff_eq, z, ↓reduceIte, emptySharp, Bool.or_eq_true, Bool.and_eq_true,
      Nat.ble_eq]
    exact Or.inr h
  · have h := prices_pos o a cache mode ok hi (Nat.le_of_lt_succ hj) z
    simp only [beq_iff_eq, z, ↓reduceIte, enoughSharp, Bool.or_eq_true, Bool.and_eq_true,
      Nat.ble_eq]
    exact Or.inr h

end Offer
end Domino.Shard
