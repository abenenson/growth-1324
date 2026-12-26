import Growth1324.Upper.Check.Receipts.IntegerScales

namespace Unified
open Sharded StanleyWilf Filter Topology

/-- Independent receipts retain both the source and the complete family size. -/
structure Work (p : Packet) : Prop where
  sides : ∀ t, ReadZ.shared (blocks p) (reads p) t = true
  copy : CopyZ.shared (blocks p) (copies p) = true
  batches : BatchZ.Family (blocks p) (reads p) 384
  destinations : ∀ j, j < 96 → window (CopyZ.destination (copies p)) j = true
  labels : ∀ j, j < 2 → window (CopyZ.tag (copies p)) j = true

variable (p : Packet) (c : Hoist.Cache (input p)) (T : PayWalk.Table 16796)
  (C : PayPack.Columns) {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}

theorem tiers (path : ContourParts.PacketReceipts (input p) d cc ns) (pos : 0 < cap)
    (cache : Hoist.Receipts (input p) c) :
    RowSource.Receipts (bundle p) c d cap ↔ tierGuards (input p) = true :=
  (RowSource.predecessor_iff (bundle p) c).trans
    ((BoundaryParts.tiersLeft_iff (input p) c path pos cache).trans
      (ContourParts.tiers_iff (input p) path).symm)

theorem restore (tier : tierGuards (input p) = true) (run : Work p) :
    Complete (input p) block 96 ∧ Complete (input p) dest 96 ∧ Complete (input p) label 2 :=
  BatchZ.typed (blocks p) (reads p) (copies p) (readBinds p) run.sides (copyBinds p)
    run.copy tier ((BatchZ.familySpec _ _).mp run.batches) run.destinations run.labels

theorem assembleShared (x : Input) (col : PayPack.Columns)
    (path : ContourParts.PacketReceipts x d cc ns) (pay : PayPack.Pass x col)
    (seed : Complete x PayShard.starts 6) (fused : Fused.tiers x = true) :
    Joint.Shared x col d cc ns := by
  simp only [Fused.tiers,Bool.and_eq_true,decide_eq_true_eq] at fused
  obtain ⟨⟨pol,factor⟩,both⟩ := fused
  exact ⟨pay.1,pay.2.1,fun i => ⟨pay.2.2 i⟩,seed,path,pol,factor,
    fun t => (both t).1,fun t => (both t).2⟩

theorem shared (path : ContourParts.PacketReceipts (input p) d cc ns) (pos : 0 < cap)
    (cache : Hoist.Receipts (input p) c) (rows : RowSource.Receipts (bundle p) c d cap)
    (pay : PayWalk.Payment (input p) c T C) (seed : Complete (input p) PayShard.starts 6) :
    Joint.Shared (input p) C d cc ns := by
  obtain ⟨_,paid⟩ := (PayWalk.pass_iff (input p) c T C cache).mp pay
  have cached := (BoundaryParts.hoist_iff (input p) c path pos).mp
    ((RowSource.predecessor_iff (bundle p) c).mp rows)
  have fused := (Hoist.fused_iff (input p) c cache).mp cached
  exact assembleShared (input p) C path paid seed fused

theorem shared_iff (pos : 0 < cap) (cache : Hoist.Receipts (input p) c) :
    (ContourParts.PacketReceipts (input p) d cc ns ∧ RowSource.Receipts (bundle p) c d cap ∧
      PayWalk.Payment (input p) c T C ∧ Complete (input p) PayShard.starts 6) ↔
    PayWalk.Full (input p) T ∧ Joint.Shared (input p) C d cc ns := by
  constructor
  · rintro ⟨path,rows,pay,seed⟩
    exact ⟨pay.source.walks,shared p c T C path pos cache rows pay seed⟩
  rintro ⟨walks,h⟩
  have cached := (Hoist.fused_iff (input p) c cache).mpr h.tiers
  have old := (BoundaryParts.hoist_iff (input p) c h.path pos).mpr cached
  exact ⟨h.path,(RowSource.predecessor_iff (bundle p) c).mpr old,
    (PayWalk.pass_iff (input p) c T C cache).mpr ⟨walks,h.payment⟩,h.seeds⟩

theorem join (path : ContourParts.PacketReceipts (input p) d cc ns) (pos : 0 < cap)
    (cache : Hoist.Receipts (input p) c) (rows : RowSource.Receipts (bundle p) c d cap)
    (pay : PayWalk.Payment (input p) c T C) (seed : Complete (input p) PayShard.starts 6)
    (keys : Complete (input p) key 128) (masks : Complete (input p) mask 96)
    (run : Work p) : Joint.Bundle (input p) C d cc ns :=
  BatchZ.bundle (blocks p) (reads p) (copies p) (shared p c T C path pos cache rows pay seed)
    keys masks (readBinds p) run.sides (copyBinds p) run.copy
    ((BatchZ.familySpec _ _).mp run.batches) run.destinations run.labels

theorem endpoint (path : ContourParts.PacketReceipts (input p) d cc ns) (pos : 0 < cap)
    (cache : Hoist.Receipts (input p) c) (rows : RowSource.Receipts (bundle p) c d cap)
    (pay : PayWalk.Payment (input p) c T C) (seed : Complete (input p) PayShard.starts 6)
    (keys : Complete (input p) key 128) (masks : Complete (input p) mask 96)
    (run : Work p) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) :=
  Joint.endpoint (join p c T C path pos cache rows pay seed keys masks run)

end Unified
