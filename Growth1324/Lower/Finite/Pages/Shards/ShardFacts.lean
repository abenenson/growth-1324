module

public import Growth1324.Lower.Finite.Pages.Lanes.LaneInequality
public import Growth1324.Lower.Finite.Pages.Lanes.ReaderNumbers

/-! # What the present reader proves about a shard

A passing shard, and a passing table of `Offer.prices`, give the real price inequality on every entry. The integer facts
come from `Growth1324.Lower.Finite.Pages.Grid.IntegerMeaning` and `Growth1324.Lower.Finite.Pages.Lanes.ReaderNumbers`,
and the exponential bound from `Growth1324.Lower.Finite.Pages.Lanes.LaneInequality`.
-/
@[expose] public section
namespace Domino.Shard
open Domino.Matched

/-- Four columns of exactly `n` stored lanes, and every lane is paid. -/
def ShardPaid (s : Shard) (n : ℕ) : Prop :=
  s.cols.length = 4 ∧ ∀ c ∈ s.cols, (c.pages.map Page.n).sum = n ∧
    ∀ p ∈ c.pages, p.n ≤ 64 ∧
      ∀ i < p.n, Paid (p.rate s.den c i) (p.debit i) (p.credit s.den c i) (p.score c i)

/-- Any lane test that proves `Paid` gives the whole shard. -/
theorem check_sound {test : Test}
    (sound : ∀ {r q s : ℕ} {z : ℤ}, test r q s z = true → Paid r q s z)
    {s : Shard} {n : ℕ} (ok : s.check n test = true) : ShardPaid s n := by
  obtain ⟨four, h⟩ := check_lanes ok
  refine ⟨four, fun c hc ↦ ⟨(h c hc).1, fun p hp ↦ ?_⟩⟩
  obtain ⟨m, l⟩ := (h c hc).2 p hp
  exact ⟨m, fun i hi ↦ sound (l i hi)⟩

theorem old_sound {s : Shard} {n : ℕ} (ok : s.check n oldTest = true) : ShardPaid s n :=
  check_sound old_paid ok

theorem fast_sound {s : Shard} {n : ℕ} (ok : s.check n fastTest = true) : ShardPaid s n :=
  check_sound fast_paid ok

section Offer
open Axes
variable (o : Offer) (a : Axes) (cache : View) (mode : ℕ)

/-- What a passing price table says about the reals. -/
def PricesPaid : Prop := ∀ i < a.w, ∀ j ≤ i,
  if i = 0 then Paid (o.budget 0 * o.budget 0) 0 (emptyCredit o a) (o.score 0 0)
  else Paid (rateOf o a i j) (debitOf o a cache mode i j) (creditOf o a cache mode i j)
    (o.score i j)

theorem prices_paid (ok : o.prices a cache mode = true) : PricesPaid o a cache mode := by
  intro i hi j hj
  by_cases z : i = 0
  · rw [ite_eq_left z]
    have h := prices_zero o a cache mode ok (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
    exact paid_of_le h.1 ((empty_iff o a).mp h.2)
  · rw [ite_eq_right z]
    have h := prices_pos o a cache mode ok hi hj z
    exact paid_of_le h.1 ((enough_iff o a cache mode i j).mp h.2)

end Offer
end Domino.Shard
