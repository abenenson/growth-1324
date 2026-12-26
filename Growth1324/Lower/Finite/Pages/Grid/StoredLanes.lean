module

public import Growth1324.Lower.Finite.Pages.Shards.StoredShard

/-! A passing check gives the shape and the test on every stored lane. -/
@[expose] public section
namespace Domino.Shard
open Domino.Matched

/-- Four columns of exactly `n` stored lanes, and the test holds on every lane. -/
theorem check_lanes {s : Shard} {n : Nat} {test : Test} (ok : s.check n test = true) :
    s.cols.length = 4 ∧ ∀ c ∈ s.cols, (c.pages.map Page.n).sum = n ∧
      ∀ p ∈ c.pages, p.n ≤ 64 ∧ ∀ i, i < p.n →
        test (p.rate s.den c i) (p.debit i) (p.credit s.den c i) (p.score c i) = true := by
  simp only [Shard.check, Bool.and_eq_true, List.all_eq_true, every, Page.lane, force_eq,
    forceInt_eq, Nat.ble_eq, List.mem_range] at ok
  exact ⟨Nat.eq_of_beq_eq_true ok.1, fun c hc ↦
    ⟨Nat.eq_of_beq_eq_true (ok.2 c hc).1, (ok.2 c hc).2⟩⟩

end Domino.Shard
