module

public import Growth1324.Lower.Finite.Pages.Shards.StoredShard

/-! # The four numbers of the reader in use

`Offer.enough` and `Offer.empty` give the inequality of the shard test on a rate, a debit, a
credit and a score. The equations hold by definition and one reordering of a
product. They are proved without Mathlib, so powers keep the instance that the
reader itself uses.
-/
@[expose] public section
namespace Domino.Shard
open Domino.Matched
open Axes (S View)

variable (o : Offer) (a : Axes) (cache : View) (mode : Nat)

def unitOf := o.denom a false/(T/D) + 1
def rateOf (i j : Nat) := o.budget i * o.budget j * D * S * B * unitOf o a
def debitOf (i j : Nat) := (B+penalty) * o.answer a cache mode i j true * D^3
def creditOf (i j : Nat) :=
  B * o.answer a cache mode i j false * D^3 + o.singles a i * o.singles a j * S * B * unitOf o a
def emptyCredit := (o.alpha a false 0 + o.alpha a false 0 * o.alpha a false 0/D) * D^2

theorem rate_shift (b c e d s t u : Nat) : b*c*e*d*s*t*u = b*c*d*s*t*u*e := by
  rw [Nat.mul_right_comm (b*c) e d, Nat.mul_right_comm (b*c*d) e s,
    Nat.mul_right_comm (b*c*d*s) e t, Nat.mul_right_comm (b*c*d*s*t) e u]

theorem demand_rate (i j : Nat) :
    o.demand i j * D * S * B * unitOf o a = rateOf o a i j * expUp (o.score i j) := by
  rw [Offer.demand, rateOf]
  exact rate_shift (o.budget i) (o.budget j) (expUp (o.score i j)) D S B (unitOf o a)

theorem enough_eq (i j : Nat) : o.enough a cache mode i j =
    Nat.ble (o.demand i j * D * S * B * unitOf o a + debitOf o a cache mode i j)
      (creditOf o a cache mode i j) := by
  simp only [Offer.enough, unitOf, debitOf, creditOf]

theorem empty_eq : o.empty a = Nat.ble (o.demand 0 0) (emptyCredit o a) := by
  simp only [Offer.empty, emptyCredit]

/-- `Offer.enough` is the payment inequality only. `Offer.prices` checks the score range. -/
theorem enough_iff (i j : Nat) : o.enough a cache mode i j = true ↔
    rateOf o a i j * expUp (o.score i j) + debitOf o a cache mode i j ≤
      creditOf o a cache mode i j := by
  rw [enough_eq, Nat.ble_eq, demand_rate]

theorem empty_iff : o.empty a = true ↔
    o.budget 0 * o.budget 0 * expUp (o.score 0 0) + 0 ≤ emptyCredit o a := by
  rw [empty_eq, Nat.ble_eq, Offer.demand, Nat.add_zero]

/-- What a passing table says about one entry. -/
theorem prices_lane (ok : o.prices a cache mode = true) {i j : Nat} (hi : i < a.w) (hj : j ≤ i) :
    (o.score i j).natAbs ≤ 32*D ∧
      (if i == 0 then o.empty a else o.enough a cache mode i j) = true := by
  simp only [Offer.prices, every, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Nat.ble_eq] at ok
  exact ok i hi j (Nat.lt_succ_of_le hj)

theorem prices_zero (ok : o.prices a cache mode = true) (hw : 0 < a.w) :
    (o.score 0 0).natAbs ≤ 32*D ∧ o.empty a = true := by
  have h := prices_lane o a cache mode ok hw (Nat.le_refl 0)
  simp only [beq_self_eq_true, ↓reduceIte] at h
  exact h

theorem prices_pos (ok : o.prices a cache mode = true) {i j : Nat} (hi : i < a.w) (hj : j ≤ i)
    (z : ¬ i = 0) : (o.score i j).natAbs ≤ 32*D ∧ o.enough a cache mode i j = true := by
  have h := prices_lane o a cache mode ok hi hj
  simp only [beq_iff_eq, z, ↓reduceIte] at h
  exact h

end Domino.Shard
