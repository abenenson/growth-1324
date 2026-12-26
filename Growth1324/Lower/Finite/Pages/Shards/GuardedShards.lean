module

public import Growth1324.Lower.Finite.Pages.Shards.PageTest

/-! # Guarded shards as one list

`Pack` keeps a shard next to the data its guard
reads, so the shard that is paid is the shard that a
quote tie reads later. No quote module is imported
here.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut
open Domino.Matched Domino.Tier
noncomputable section

/-- A shard, the page lengths that the caller requires, and one stored row for each page. -/
structure Pack where
  lens : List ℕ
  shard : Shard
  rows : List (List Cost.Cells)

/-- Every shard of the list passes the strict guard on one pair of bank words. -/
def packsOk (Cs Fs : ℕ) (K : List Pack) : Bool :=
  K.all fun k ↦ guardShard k.lens Cs Fs k.shard k.rows

/-- What `quotes_checked` needs from the shards: a positive denominator and payment. -/
theorem packs_paid {Cs Fs : ℕ} {w : Wide} {l : Ladder} (bank : w.check l = true)
    (short : (Cost.shortBank Cs Fs).check w = true) {K : List Pack}
    (ok : packsOk Cs Fs K = true) :
    ∀ s ∈ K.map Pack.shard, 0 < s.den ∧ ∃ m, ShardPaid s m := by
  intro s hs
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hs
  have h := guardShard_paid bank short (List.all_eq_true.mp ok k hk)
  exact ⟨h.1,k.lens.sum,h.2.2.2⟩

/-- One zero denominator refuses the whole list, whether or not that shard has pages. -/
theorem packsOk_den {Cs Fs : ℕ} {K : List Pack} {k : Pack} (hk : k ∈ K)
    (h0 : k.shard.den = 0) : packsOk Cs Fs K = false :=
  Bool.eq_false_iff.mpr fun ok ↦ by
    have h := List.all_eq_true.mp ok k hk
    simp only [guardShard,Bool.and_eq_true,Nat.ble_eq] at h
    obtain ⟨hd,_⟩ := h
    omega

end
end Domino.Shard.Cut
