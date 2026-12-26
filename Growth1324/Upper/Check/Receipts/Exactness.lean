import Growth1324.Upper.Check.Receipts.LocalGuards
import Growth1324.Upper.Check.Receipts.JointExact

namespace Unified
open Sharded

structure Extra (p : Packet) : Prop where
  sides : ∀ t, ReadZ.shared (blocks p) (reads p) t = true
  copy : CopyZ.shared (blocks p) (copies p) = true
  active : ∀ i, blockExtra (blocks p) (reads p) i
  requested : ∀ i, destExtra (copies p) i
  marked : ∀ l, labelExtra (copies p) l

variable (p : Packet)

theorem points (ok : ∀ t, ReadZ.shared (blocks p) (reads p) t = true) :
    BatchZ.Family (blocks p) (reads p) 384 ↔ ∀ i, ReadZ.item (blocks p) (reads p) i = true :=
  (BatchZ.familySpec _ _).trans ((BatchZ.windows _ _ ok).trans
    ((Sharded.blocks _).trans PayCheck.all_sites))

theorem pointRows (x : Input) :
    Complete x block 96 ↔ ∀ i, Sharded.row x i = true :=
  (block_iff x).trans PayCheck.all_sites

theorem pointCopies (x : Input) :
    Complete x dest 96 ∧ Complete x label 2 ↔
    (∀ i, Sharded.destination x i = true) ∧ ∀ l, Sharded.tag x l = true :=
  (copies_iff x).trans (Bool.and_eq_true_iff.trans (and_congr PayCheck.all_sites PayCheck.all_sites))

theorem work_iff (tier : tierGuards (input p) = true) :
    Work p ↔ Extra p ∧ Complete (input p) block 96 ∧
      Complete (input p) dest 96 ∧ Complete (input p) label 2 := by
  have fac := CopyZ.fromTier tier
  have b := blockExact (blocks p) (reads p) (readBinds p)
  have d := destExact (blocks p) (reads p) (copies p) (copyBinds p)
  have l := labelExact (copies p) (copyBinds p)
  constructor
  · intro run
    have h := (points p run.sides).mp run.batches
    have dst := PayCheck.all_sites.mp ((Sharded.blocks _).mp run.destinations)
    have lab := PayCheck.all_sites.mp ((Sharded.labels _).mp run.labels)
    exact ⟨⟨run.sides,run.copy,fun i => ((b run.sides i).mp (h i)).1,
      fun i => ((d run.copy fac i (h i)).mp (dst i)).1,
      fun i => ((l (Bool.and_eq_true_iff.mp run.copy).1 fac i).mp (lab i)).1⟩,restore p tier run⟩
  rintro ⟨extra,rows,copy⟩
  have h (i) := (b extra.sides i).mpr ⟨extra.active i,(pointRows _).mp rows i⟩
  obtain ⟨dst,lab⟩ := (pointCopies _).mp copy
  exact ⟨extra.sides,extra.copy,(points p extra.sides).mpr h,
    (Sharded.blocks _).mpr (PayCheck.all_sites.mpr fun i =>
      (d extra.copy fac i (h i)).mpr ⟨extra.requested i,dst i⟩),
    (Sharded.labels _).mpr (PayCheck.all_sites.mpr fun i =>
      (l (Bool.and_eq_true_iff.mp extra.copy).1 fac i).mpr ⟨extra.marked i,lab i⟩)⟩

structure Receipts (p : Packet) (c : Hoist.Cache (input p)) (T : PayWalk.Table 16796)
    (C : PayPack.Columns) (d : ContourParts.Directory) (cc cap : ℕ) (ns : List ℕ) : Prop where
  path : ContourParts.PacketReceipts (input p) d cc ns
  pos : 0 < cap
  cache : Hoist.Receipts (input p) c
  rows : RowSource.Receipts (bundle p) c d cap
  pay : PayWalk.Payment (input p) c T C
  seed : Complete (input p) PayShard.starts 6
  keys : Complete (input p) key 128
  masks : Complete (input p) mask 96
  work : Work p

variable (c : Hoist.Cache (input p)) (T : PayWalk.Table 16796) (C : PayPack.Columns)
    (d : ContourParts.Directory) (cc cap : ℕ) (ns : List ℕ)

theorem equivalent :
    Receipts p c T C d cc cap ns ↔ 0 < cap ∧ Hoist.Receipts (input p) c ∧
      PayWalk.Full (input p) T ∧ Extra p ∧ Joint.Bundle (input p) C d cc ns := by
  constructor
  · intro r
    have tier := (tiers p c r.path r.pos r.cache).mp r.rows
    exact ⟨r.pos,r.cache,r.pay.source.walks,((work_iff p tier).mp r.work).1,
      join p c T C r.path r.pos r.cache r.rows r.pay r.seed r.keys r.masks r.work⟩
  rintro ⟨pos,h,walks,g,j⟩
  obtain ⟨path,rows,pay,seed⟩ :=
    (shared_iff p c T C (d := d) (cc := cc) (ns := ns) pos h).mpr ⟨walks,j.shared⟩
  have tier := (tiers p c path pos h).mp rows
  exact ⟨path,pos,h,rows,pay,seed,j.keys,j.masks,
    (work_iff p tier).mpr ⟨g,j.blocks,j.copies,j.labels⟩⟩

theorem accept_iff :
    Receipts p c T C d cc cap ns ↔ 0 < cap ∧ Hoist.Receipts (input p) c ∧
      PayWalk.Full (input p) T ∧ Extra p ∧ Joint.Limits (input p) C ∧
      ContourParts.PacketReceipts (input p) d cc ns ∧ Sharded.accept (input p) = true := by
  rw [equivalent,Joint.bundleIff]

end Unified
