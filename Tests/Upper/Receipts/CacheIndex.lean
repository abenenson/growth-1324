import Growth1324.Upper.Check.Receipts.SharedNumbering
import Tests.Upper.Receipts.DyadicLiterals
import Tests.Support.Shared.Refuses

namespace UnifiedTests
open Unified Sharded

variable (p : Packet) (c : Hoist.Cache (input p)) (T : PayWalk.Table 16796)
    (C : PayPack.Columns) {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}

theorem client (path : ContourParts.PacketReceipts (input p) d cc ns) (pos : 0 < cap)
    (cache : Hoist.Receipts (input p) c) (rows : RowSource.Receipts (bundle p) c d cap)
    (walks : ∀ j : Fin 5, PayWalk.run (input p) T j.val = true)
    (pre : PayWalk.pre (input p) c T C = true)
    (base : Complete (input p) PayShard.foundation 5)
    (codes : ∀ i : Fin 23714, PayPack.checkAt C (input p) i = true)
    (seed : Complete (input p) PayShard.starts 6)
    (keys : Complete (input p) key 128) (masks : Complete (input p) mask 96)
    (sides : ∀ t, ReadZ.shared (Unified.blocks p) (reads p) t = true)
    (copy : CopyZ.shared (Unified.blocks p) (copies p) = true)
    (batches : ∀ j, j < 384 → BatchZ.subwindow (Unified.blocks p) (reads p) j = true)
    (dst : ∀ j, j < 96 → window (CopyZ.destination (copies p)) j = true)
    (lab : ∀ j, j < 2 → window (CopyZ.tag (copies p)) j = true) :
    Receipts p c T C d cc cap ns := by
  have full : PayWalk.Full (input p) T := fun j => ⟨walks j⟩
  have src := (PayWalk.pre_iff (input p) c T C cache).mpr ⟨full,pre⟩
  exact ⟨path,pos,cache,rows,⟨src,base,codes⟩,seed,keys,masks,
    ⟨sides,copy,⟨fun j hj => ⟨batches j hj⟩⟩,dst,lab⟩⟩

variable (a : PayWalk.Numbered)

def typedPlans (z : BlockZ.PlanZ (RowSource.input (PayWalk.bundle a)))
    (k : CopyZ.PlanC (RowSource.input (PayWalk.bundle a)))
    (v : Hoist.Cache (RowSource.input (PayWalk.bundle a))) :
    BlockZ.PlanZ (SitePacket.input (site a)) × CopyZ.PlanC (SitePacket.input (site a)) ×
      Hoist.Cache (SitePacket.input (site a)) := (z,k,v)

def typedData (z : BlockZ.PlanZ (RowSource.input (PayWalk.bundle a))) (t : Bool) :
    BlockZ.Data (RowSource.tier (a.decks t)) := z.data t

theorem typedBundle (j : Joint.Bundle (RowSource.input (PayWalk.bundle a)) C d cc ns) :
    Joint.Bundle (SitePacket.input (site a)) C d cc ns := j

theorem column (i : Fin 16796) (j : Fin 26) :
    (GlobalCheck.payBook (RowSource.input (PayWalk.bundle a)).data).φ i j =
      ((a.features (SiteIndex.unrank i))[j.val]?.getD 0 : ℤ) - 2^42 := by
  refuses "Did not find an occurrence of the pattern" rw [SitePacket.column (site a)]
  exact SitePacket.column (site a) i j

theorem genericBase (x : Input) (v : Hoist.Cache x) (W : PayWalk.Table x.data.n)
    (h : PayWalk.Payment x v W C) : Complete x PayShard.foundation (PayShard.pieces x.data.n) := by
  refuses exact h.base
  rw [(PayWalk.sizes x).1]
  exact h.base

theorem fixedBase (h : PayWalk.Payment (input p) c T C) :
    Complete (input p) PayShard.foundation (PayShard.pieces (input p).data.n) := by
  refuses exact h.base
  exact genericBase C (input p) c T h

theorem disconnected (b : RowSource.Bundle) (x : SitePacket.Data) (_width : b.n = 16796)
    (_other : Complete (RowSource.input b) block 96) (ok : Complete (SitePacket.input x) block 96) :
    Complete (SitePacket.input x) block 96 := by
  refuses exact _other
  exact ok

theorem changedRows (alt : (i : Fin 392348) →
    Assembly.Block (RowSource.tier (a.decks (a.p.coarse i.val))))
    (_other : Complete (SitePacket.input {site a with rows := alt}) block 96)
    (ok : Complete (SitePacket.input (site a)) block 96) :
    Complete (SitePacket.input (site a)) block 96 := by
  refuses exact _other
  exact ok

theorem caps (_walk : Joint.Bundle (input p) C d cap ns)
    (h : Joint.Bundle (input p) C d cc ns) : Joint.Bundle (input p) C d cc ns := by
  refuses exact _walk
  exact h

theorem rankNeedsProof (f : Fin 16796 → List ℕ) (i : Fin 16796) :
    f i = f (SiteIndex.rank (SiteIndex.unrank i)) := by
  refuses "is not definitionally equal to" rfl
  exact of_decide_eq_true (rankSource f i)

theorem wrongCache (v : Hoist.Cache (input p)) (_other : Hoist.Receipts (input p) v)
    (ok : Hoist.Receipts (input p) c) : Hoist.Receipts (input p) c := by
  refuses exact _other
  exact ok

/-- The factor conclusion has forgotten the cache index. Any validated
cache and row path on this packet suffice with the contour receipts, positive cap and `Work p`. -/
theorem otherPath (v : Hoist.Cache (input p)) (path : ContourParts.PacketReceipts (input p) d cc ns)
    (pos : 0 < cap) (hv : Hoist.Receipts (input p) v)
    (rows : RowSource.Receipts (bundle p) v d cap) (run : Work p) :
    Complete (input p) dest 96 ∧ Complete (input p) label 2 := by
  have factor := CopyZ.fromTier ((tiers p v path pos hv).mp rows)
  have windows := (BatchZ.windows _ _ run.sides).mp ((BatchZ.familySpec _ _).mp run.batches)
  exact CopyZ.complete (Unified.blocks p) (reads p) (copies p) (copyBinds p) run.copy factor
    windows run.destinations run.labels

end UnifiedTests
