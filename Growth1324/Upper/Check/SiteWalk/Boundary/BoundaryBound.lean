import Growth1324.Upper.Check.SiteWalk.SiteLoop

/-! One cached book, two tier headers, independent ordinal receipts and the
original two walk chains. Joining is entirely propositional. -/
namespace BoundaryParts
open Sharded GlobalCheck Assembly StanleyWilf Filter Topology

variable (x : Input) (c : Hoist.Cache x) {d : ContourParts.Directory}
  {cc cap : ℕ} {ns : List ℕ}

def headers : Bool :=
  let s := x.data
  decide (∀ t : Bool, header s.e (book s) (s.tiers t) = true) && sitesOnce x c

structure Receipts (x : Input) (c : Hoist.Cache x) (d : ContourParts.Directory)
    (cap : ℕ) : Prop where
  once : headers x c = true
  ranges : ∀ t a, Complete x c t a
  walks : ∀ t, TierWalk.Chain x t d.size cap 0 (TierWalk.startStack x t)

theorem remaining_iff :
    TierWalk.remaining x c = true ↔ headers x c = true ∧ ∀ t a, Complete x c t a := by
  simp only [TierWalk.remaining,headers,Bool.and_eq_true,decide_eq_true_eq,sitesOnce_iff,local_iff]
  constructor
  · rintro ⟨shared,h⟩
    refine ⟨⟨fun t => (h t).1.1,shared,fun t => (h t).2⟩,?_⟩
    intro t a
    cases a with
    | slots => exact (slots_iff x c t).mpr (h t).1.2.1
    | rows => exact (rows_iff x c t).mpr (h t).1.2.2
  rintro ⟨⟨h,shared,extra⟩,rs⟩
  exact ⟨shared,fun t => ⟨⟨h t,(slots_iff x c t).mp (rs t .slots),
    (rows_iff x c t).mp (rs t .rows)⟩,extra t⟩⟩

theorem predecessor_iff :
    Receipts x c d cap ↔ TierWalk.Receipts x c d cap := by
  constructor
  · exact fun h => ⟨(remaining_iff x c).mpr ⟨h.once,h.ranges⟩,h.walks⟩
  intro h
  obtain ⟨once,rs⟩ := (remaining_iff x c).mp h.residual
  exact ⟨once,rs,h.walks⟩

theorem hoist_iff (r : ContourParts.PacketReceipts x d cc ns) (pos : 0 < cap) :
    Receipts x c d cap ↔ Hoist.tiers x c = true :=
  (predecessor_iff x c).trans (TierWalk.hoist_iff x c r pos)
/-- With contour and cache receipts and a positive walk cap, boundary receipts are equivalent to passing the remaining tier test. -/
theorem tiersLeft_iff (r : ContourParts.PacketReceipts x d cc ns) (pos : 0 < cap)
    (h : Hoist.Receipts x c) :
    Receipts x c d cap ↔ ContourParts.tiersLeft x = true :=
  (predecessor_iff x c).trans (TierWalk.tiersLeft_iff x c r pos h)
/-- Given the contour, positive cap, cache, tier, payment, seed and completeness hypotheses, obtain Bound 12 and a limiting root at most 11999/1000. -/
theorem endpoint (r : ContourParts.PacketReceipts x d cc ns) (pos : 0 < cap)
    (h : Hoist.Receipts x c) (tier : Receipts x c d cap)
    (pay : PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true)
    (seed : Graph.Binding.Mask.seeds x.data.d x.data.p = true)
    (keys : Sharded.Complete x key 128) (masks : Sharded.Complete x mask 96)
    (rows : Sharded.Complete x block 96) (copies : Sharded.Complete x dest 96)
    (tags : Sharded.Complete x label 2) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) :=
  TierWalk.endpoint x c r pos h ((predecessor_iff x c).mp tier) pay seed keys masks rows copies tags

end BoundaryParts
