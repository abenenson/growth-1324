import Growth1324.Upper.Check.Rows.Batches.SingleRows
import Growth1324.Upper.Check.Receipts.Evidence

/-! A checked alternative to the unbatched arm of `Growth1324.Upper.Check.Receipts.Evidence`.
`evidence_iff` accounts for both constant checks. The endpoint takes only the new receipts. -/

namespace GaugeMask
open Gauge Sharded PayTab
open BatchZ (Checked TierK subwindowK Family familySpec subwindowEq expected expectedChecked)

variable (p : Packet) (K : Bool → TierK)

/-- The tier checks and the windows refer to the same plan and literal records. -/
structure Windows (p : Packet) (K : Bool → TierK) : Prop where
  checked : Checked (Unified.blocks (packet p)) K
  valid : ∀ j, j < 384 →
    subwindowK (Unified.blocks (packet p)) (Unified.reads (packet p)) K j = true

/-- A family of unchecked window results cannot discharge the constant guard. -/
theorem windows_iff : Windows p K ↔ Checked (Unified.blocks (packet p)) K ∧
    Family (Unified.blocks (packet p)) (Unified.reads (packet p)) 384 := by
  rw [familySpec]
  constructor
  · intro h
    refine ⟨h.checked, fun j hj => ?_⟩
    rw [← subwindowEq _ _ K h.checked]
    exact h.valid j hj
  rintro ⟨ok, h⟩
  refine ⟨ok, fun j hj => ?_⟩
  rw [subwindowEq _ _ K ok]
  exact h j hj

/-- The original non-window obligations, with checked single-row windows. -/
structure Work (p : Packet) (K : Bool → TierK) : Prop where
  sides : ∀ t, ReadZ.shared (Unified.blocks (packet p)) (Unified.reads (packet p)) t = true
  copy : CopyZ.shared (Unified.blocks (packet p)) (Unified.copies (packet p)) = true
  batches : Windows p K
  destinations : ∀ j, j < 96 → window (CopyZ.destination (Unified.copies (packet p))) j = true
  labels : ∀ j, j < 2 → window (CopyZ.tag (Unified.copies (packet p))) j = true

theorem work_iff : Work p K ↔ Checked (Unified.blocks (packet p)) K ∧
    Unified.Work (packet p) := by
  constructor
  · intro h
    obtain ⟨ok, rows⟩ := (windows_iff p K).mp h.batches
    exact ⟨ok, h.sides, h.copy, rows, h.destinations, h.labels⟩
  rintro ⟨ok, h⟩
  exact ⟨h.sides, h.copy, (windows_iff p K).mpr ⟨ok, h.batches⟩, h.destinations, h.labels⟩

variable (v : TreeCache (input p)) (C : PayShare.Columns)
  {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}

/-- Same trees, columns, directory and packet as the original client. -/
structure Evidence (p : Packet) (K : Bool → TierK) (v : TreeCache (input p))
    (C : PayShare.Columns) (d : ContourParts.Directory) (cc cap : ℕ) (ns : List ℕ) : Prop where
  path : ContourParts.PacketReceipts (input p) d cc ns
  pos : 0 < cap
  ready : Ready (input p) v
  paid : PaySite.Paid (input p) v C
  fixed : PayHeader.fixed (input p)
  sites : Five (input p) (BasisHeader.residual (input p) v)
  packed : ∀ t, BasisZ.check (tables p t) C = true
  extra : ∀ t, Five (input p) (ExtraZ.siteOK (input p).data.e (input p).data.q (tables p t) 40)
  ranges : ∀ t j, PayBranch.Full (bundle p) v t j
  chains : ∀ t, TierWalk.Chain (input p) t d.size cap 0 (TierWalk.startStack (input p) t)
  seed : Complete (input p) PayShard.starts 6
  keys : Complete (input p) key 128
  masks : Complete (input p) mask 96
  work : Work p K

/-- No old batch or work receipt is required in the forward direction. -/
theorem evidence_iff : Evidence p K v C d cc cap ns ↔ Checked (Unified.blocks (packet p)) K ∧
    Gauge.Evidence p v C d cc cap ns := by
  constructor
  · intro h
    obtain ⟨ok, w⟩ := (work_iff p K).mp h.work
    exact ⟨ok, h.path, h.pos, h.ready, h.paid, h.fixed, h.sites, h.packed, h.extra,
      h.ranges, h.chains, h.seed, h.keys, h.masks, w⟩
  rintro ⟨ok, h⟩
  exact ⟨h.path, h.pos, h.ready, h.paid, h.fixed, h.sites, h.packed, h.extra,
    h.ranges, h.chains, h.seed, h.keys, h.masks, (work_iff p K).mpr ⟨ok, h.work⟩⟩

/-- Canonical constants suffice for every old receipt. -/
theorem exists_iff : (∃ K, Evidence p K v C d cc cap ns) ↔ Gauge.Evidence p v C d cc cap ns :=
  ⟨fun ⟨K, h⟩ => ((evidence_iff p K v C).mp h).2,
    fun h => ⟨expected (Unified.blocks (packet p)),
      (evidence_iff p _ v C).mpr ⟨expectedChecked _, h⟩⟩⟩

open StanleyWilf Filter Topology

/-- The unchanged conditional conclusion on the same packet. -/
theorem endpoint (h : Evidence p K v C d cc cap ns) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) :=
  Gauge.endpoint p v C ((evidence_iff p K v C).mp h).2

end GaugeMask
