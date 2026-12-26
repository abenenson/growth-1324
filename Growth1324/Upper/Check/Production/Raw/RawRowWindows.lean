import Growth1324.Upper.Check.Production.Raw.RawTransfer
import Growth1324.Upper.Check.Rows.Dense.Windows.RowBank

/-! The row windows from `Gauge.windows_bank` use the raw checks, pins and a separate `rankOK` test
along with canonicity, ties, decoding and a passing bank check at every address. -/

namespace RawJoin
open Assembly Sharded Graph.Binding
open BatchZ (Canonical)
open BatchZ.Bank (Decoder Entries Tie Decodes)

variable {α : Type} {p : Gauge.Packet} {T : Bank} (h : Pins p T)
include h

/-- A tie to the raw plan is a tie to the plan of the packet. -/
theorem Pins.tie {D : Decoder α} {bank : Entries α} {i : BatchZ.Addr}
    (t : Tie D bank T.plan T.joint.store i) : Tie D bank p.p T.joint.store i := by
  obtain ⟨x,read,lit⟩ := t
  refine ⟨x,read,lit.trans ?_⟩
  unfold BatchZ.Bank.fromPlan BatchZ.tier
  rw [h.graph.coarse i.isLt,show p.p.use i.val = T.plan.use i.val from h.graph.linked.use _ i.isLt]

theorem Pins.windows (r : Raw T) (rank : T.rankOK = true) (D : Decoder α) (bank : Entries α)
    (can : Canonical (Unified.blocks (Gauge.packet p)))
    (tie : ∀ i, Tie D bank T.plan T.joint.store i)
    (dec : ∀ i, Decodes D (Unified.reads (Gauge.packet p)) T.joint.store i)
    (pass : ∀ i, BatchZ.Bank.check D bank i = true) : GaugeMask.Windows p T.tiers :=
  Gauge.windows_bank p T.tiers T.joint.store D bank can (h.masks r.masks)
    (BatchZ.served_joint h.graph.agree) (h.records r.work.records)
    (fun t => (h.sides t).trans (r.work.sides t)) (h.rank rank true) (h.rank rank false)
    (fun i => h.tie (tie i)) dec pass

/-- The evidence with raw rows. Only `paid`, `ranges` and `chains` keep their present form. -/
theorem evidence_of_bank (r : Raw T) (rank : T.rankOK = true) (D : Decoder α)
    (bank : Entries α) (can : Canonical (Unified.blocks (Gauge.packet p)))
    (tie : ∀ i, Tie D bank T.plan T.joint.store i)
    (dec : ∀ i, Decodes D (Unified.reads (Gauge.packet p)) T.joint.store i)
    (pass : ∀ i, BatchZ.Bank.check D bank i = true)
    (paid : PaySite.Paid (Gauge.input p) (T.cache p) T.columns)
    (ranges : ∀ t j, PayBranch.Full (Gauge.bundle p) (T.cache p) t j)
    (chains : ∀ t, TierWalk.Chain (Gauge.input p) t T.dir.size T.cap 0
      (TierWalk.startStack (Gauge.input p) t)) :
    GaugeMask.Evidence p T.tiers (T.cache p) T.columns T.dir T.cc T.cap T.ns :=
  evidence_of_raw h r ⟨paid,ranges,chains,(h.windows r rank D bank can tie dec pass).valid⟩

end RawJoin
