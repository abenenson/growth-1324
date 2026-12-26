import Growth1324.Upper.Check.Receipts.Receipts
import Tests.Support.Shared.Refuses

/-! Symbolic controls over arbitrary plans. No packet data is evaluated. -/
namespace GaugeMaskTests
open BatchZ

variable {z : Sharded.Input} (a : BlockZ.PlanZ z) (t : Bool)

/-- Changing any component of an accepted record fails the Boolean check. -/
theorem changed {k k' : TierK} (ok : constsOK a t k = true) (bad : k' ≠ k) :
    constsOK a t k' = false := by
  apply Bool.eq_false_of_not_eq_true
  intro pass
  exact bad (((constsOK_iff a t _).mp pass).trans ((constsOK_iff a t _).mp ok).symm)

/-- Swapping tiers fails even if all numerical fields match. -/
theorem wrongTier {k : TierK} (ok : constsOK a (!t) k = true) :
    constsOK a t k = false := by
  apply Bool.eq_false_of_not_eq_true
  intro pass
  have eq := ((constsOK_iff a (!t) k).mp ok).symm.trans ((constsOK_iff a t k).mp pass)
  exact (Bool.not_eq_self t).mp (congrArg TierK.tag eq)

theorem badMask {k : TierK} (ok : constsOK a t k = true) :
    constsOK a t { k with rowMask := k.rowMask + 1 } = false :=
  changed a t ok fun e => Nat.succ_ne_self _ (congrArg TierK.rowMask e)

theorem badSquare {k : TierK} (ok : constsOK a t k = true) :
    constsOK a t { k with sq := { k.sq with target := k.sq.target + 1 } } = false :=
  changed a t ok fun e =>
    Nat.succ_ne_self _ (congrArg (fun x : TierK => x.sq.target) e)

theorem inactive (v : ReadZ.PlanR a) (K : Bool → TierK) (i : Addr)
    (h : z.data.p.use i = 0) : oneK a v K i = true := by simp [oneK, h]

open Gauge PayTab
variable (p q : Packet) (K L : Bool → TierK)

/-- A bad guard blocks the client even if every window passes. -/
theorem reject (bad : constsOK (Unified.blocks (packet p)) t (K t) = false)
    (v : TreeCache (input p)) (C : PayShare.Columns) (d : ContourParts.Directory)
    (cc cap : ℕ) (ns : List ℕ) : ¬ GaugeMask.Evidence p K v C d cc cap ns := by
  intro h
  exact Bool.noConfusion (bad.symm.trans (h.work.batches.checked t))

/-- Both windows determine exactly the same constants. -/
theorem sameConstants (left : GaugeMask.Windows p K) (right : GaugeMask.Windows p L) :
    K = L := by
  funext b
  exact ((constsOK_iff _ _ _).mp (left.checked b)).trans
    ((constsOK_iff _ _ _).mp (right.checked b)).symm

theorem distinctRejected (left : GaugeMask.Windows p K) (bad : K ≠ L) :
    ¬ GaugeMask.Windows p L := fun right => bad (sameConstants p K L left right)

theorem indices (_foreign : GaugeMask.Windows q K)
    (_old : Family (Unified.blocks (packet p)) (Unified.reads (packet p)) 384)
    (good : GaugeMask.Windows p K) : GaugeMask.Windows p K := by
  refuses exact _foreign
  refuses exact _old
  exact good

end GaugeMaskTests
