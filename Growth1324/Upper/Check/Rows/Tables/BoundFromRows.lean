import Growth1324.Upper.Check.Rows.Tables.RowWindows

/-! Every receipt is indexed by the same constructed packet. -/
namespace RowSource
open Sharded GlobalCheck StanleyWilf Filter Topology

variable (b : Bundle) (c : Hoist.Cache (input b)) {d : ContourParts.Directory}
  {cc cap : ℕ} {ns : List ℕ}

structure Receipts (b : Bundle) (c : Hoist.Cache (input b)) (d : ContourParts.Directory)
    (cap : ℕ) : Prop where
  once : BoundaryParts.headers (input b) c = true
  windows : ∀ t a, Full b c t a
  walks : ∀ t, TierWalk.Chain (input b) t d.size cap 0 (TierWalk.startStack (input b) t)
/-- The constructed packet has row receipts exactly when it has the corresponding boundary receipts for the same cache, directory and cap. -/
theorem predecessor_iff :
    Receipts b c d cap ↔ BoundaryParts.Receipts (input b) c d cap := by
  constructor
  · exact fun h => ⟨h.once,fun t => (complete_iff b c t).mp (h.windows t),h.walks⟩
  exact fun h => ⟨h.once,fun t => (complete_iff b c t).mpr (h.ranges t),h.walks⟩
/-- Given the contour, positive cap, cache, tier, payment, seed and completeness hypotheses, obtain Bound 12 and a limiting root at most 11999/1000. -/
theorem endpoint (r : ContourParts.PacketReceipts (input b) d cc ns) (pos : 0 < cap)
    (h : Hoist.Receipts (input b) c) (tiers : Receipts b c d cap)
    (pay : PayCheck.check b.e b.q b.d (payBook (input b).data) = true)
    (seed : Graph.Binding.Mask.seeds b.d b.p = true)
    (keys : Complete (input b) key 128) (masks : Complete (input b) mask 96)
    (rows : Complete (input b) block 96) (copies : Complete (input b) dest 96)
    (tags : Complete (input b) label 2) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) :=
  BoundaryParts.endpoint (input b) c r pos h ((predecessor_iff b c).mp tiers)
    pay seed keys masks rows copies tags

end RowSource
