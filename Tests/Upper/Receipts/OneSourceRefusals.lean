import Tests.Upper.Receipts.CacheIndex
import Tests.Upper.Payments.WalkRefusals
import Tests.Upper.Rows.Batches.Groups
import Tests.Support.Shared.Refuses

namespace UnifiedTests
open Unified Sharded

variable (p q : Packet) (c v : Hoist.Cache (input p)) (T V : PayWalk.Table 16796)
    (C D : PayPack.Columns) (w : Literals p) {d : ContourParts.Directory} {cc cap : ℕ}
    {ns : List ℕ}

theorem packetIndex (_wrong : Work q) (good : Work p) : Work p := by
  refuses exact _wrong
  exact good

def copyIndex (_wrong : CopyZ.PlanC (input q)) : CopyZ.PlanC (input p) := by
  refuses exact _wrong
  exact copies p

theorem batchIndex (_wrong : BatchZ.Family (Unified.blocks q) (reads q) 384)
    (_short : BatchZ.Family (Unified.blocks p) (reads p) 383) (h : Work p) :
    BatchZ.Family (Unified.blocks p) (reads p) 384 := by
  refuses exact _wrong
  refuses exact _short
  exact h.batches

theorem destCount (_short : Complete (input p) dest 95) (h : Complete (input p) dest 96) :
    Complete (input p) dest 96 := by
  refuses exact _short
  exact h

theorem ordinal (i j : Fin 5) (ok : PayWalk.Ticket (input p) T i.val)
    (_ordinal : PayWalk.Ticket (input p) T j.val) (_table : PayWalk.Ticket (input p) V i.val)
    (_packet : PayWalk.Ticket (input q) T i.val) (_sixth : PayWalk.Ticket (input p) T 5) :
    PayWalk.Ticket (input p) T i.val := by
  refuses exact _ordinal
  refuses exact _table
  refuses exact _packet
  refuses exact _sixth
  exact ok

theorem sources (u : Hoist.Cache (input q)) (ok : PayWalk.Source (input p) c T C)
    (_table : PayWalk.Source (input p) c V C) (_cache : PayWalk.Source (input p) v T C)
    (_packet : PayWalk.Source (input q) u T C) (_columns : PayWalk.Source (input p) c T D)
    (_pre : PayWalk.pre (input p) c T C = true) (_checked : PayPack.Checked (input p) C) :
    PayWalk.Source (input p) c T C := by
  refuses exact _table
  refuses exact _cache
  refuses exact _columns
  refuses exact _packet
  refuses exact _pre
  refuses exact _checked
  exact ok

theorem tail :
    PayWalk.pre (input p) c (WalkHostile.poisoned (input p)) C =
      PayWalk.pre (input p) c (PayWalk.model (input p)) C ∧
    ¬ Receipts p c (WalkHostile.poisoned (input p)) C d cc cap ns := by
  obtain ⟨same,bad⟩ := WalkHostile.poison_pre (input p) c C
  exact ⟨same,fun h => bad h.pay.source⟩

theorem last (i : Fin 392348) (hi : i.val = 392347)
    (bad : ReadZ.item (Unified.blocks p) (reads p) i ≠ true)
    (ok : ∀ t, ReadZ.shared (Unified.blocks p) (reads p) t = true) :
    BatchZ.subwindow (Unified.blocks p) (reads p) 383 ≠ true ∧ ¬ Work p := by
  have no := BatchZ.missingLast _ _ ok i hi bad
  exact ⟨no.1,fun h => no.2 ((BatchZ.familySpec _ _).mp h.batches)⟩

theorem mismatch (t : Bool) (bad : (p.side t).e ≠ 40+(p.side t).readLayout.f) :
    ¬ Work p := fun h => bad (common p t (h.sides t)).1

theorem badRead (t : Bool) (bad : (p.side t).r+1 ≠ 40+(p.side t).readLayout.h) :
    ¬ Work p := fun h => bad ((scales_iff _).mp (guarded p t (h.sides t))).2.1

theorem badFloor (j : Fin p.move.layout.k)
    (bad : p.move.layout.cap j < (p.side false).constants.wc) : ¬ Work p := by
  intro h
  exact bad.not_ge (of_decide_eq_true (Bool.and_eq_true_iff.mp h.copy).2 j)

theorem missingDest (i : Fin 392348) (s : Fin 8) (hit : CopyZ.requested p.p i s)
    (missing : p.u.dest i s = none) : ¬ Work p := by
  intro h
  have ok := PayCheck.all_sites.mp ((Sharded.blocks _).mp h.destinations) i
  have pass := PayCheck.all_sites.mp ok s
  change (if CopyZ.requested p.p i s then
    CopyZ.compareZ (p.policy true) (transfer p.move) p.move.layout (p.out i s)
      (p.move.dest i s) (p.u.dest i s) else true) = true at pass
  rw [ite_eq_left hit,missing] at pass
  exact Bool.noConfusion pass

theorem missingLabel (l : Fin 6919) (mark : CopyZ.marked p.p l)
    (missing : p.u.label l = none) : ¬ Work p := by
  intro h
  have pass := PayCheck.all_sites.mp ((Sharded.labels _).mp h.labels) l
  change (if CopyZ.marked p.p l then CopyZ.fits p.move.layout (p.label l) &&
    CopyZ.compareZ (p.policy true) (transfer p.move) p.move.layout (p.label l)
      (p.move.label l) (p.u.label l) else true) = true at pass
  rw [ite_eq_left mark,Bool.and_eq_true,missing] at pass
  exact Bool.noConfusion pass.2

theorem staleF (t : Bool) (i : Fin 8) (l : Fin (p.decks t).l) (k : Fin 26)
    (bad : matchesAt (w.F t i l k) (p.side t).readLayout.f ((p.side t).readLayout.F i l k) ≠ true) :
    ¬ Agrees p w := fun h =>
  bad (PayCheck.all_sites.mp (((literal_iff p w).mpr h).1 t i l).1 k)

theorem staleDest (i : Fin 392348) (s : Fin 8) (hit : CopyZ.requested p.p i s)
    (bad : matchesAt (w.dest i s) p.move.layout.g (p.move.dest i s) ≠ true) :
    ¬ Agrees p w := fun h => bad (((literal_iff p w).mpr h).2.2.2.2.1 i s hit)

theorem staleLabel (l : Fin 6919) (mark : CopyZ.marked p.p l)
    (bad : matchesAt (w.label l) p.move.layout.g (p.move.label l) ≠ true) :
    ¬ Agrees p w := fun h => bad (((literal_iff p w).mpr h).2.2.2.2.2 l mark)

theorem lostBit (n : ℕ) (x y : ℤ) (odd : ∀ z : ℤ, x ≠ 2*z) :
    matchesAt ⟨n+1,x⟩ n y ≠ true := by
  intro h
  have e := (lower ⟨n+1,x⟩ n (Nat.le_succ _) y).mp h
  apply odd y
  simpa [mul_comm] using e

end UnifiedTests
