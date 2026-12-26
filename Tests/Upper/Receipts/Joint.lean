import Growth1324.Upper.Check.Numbering.AdjacentIntervals
import Growth1324.Upper.Check.Receipts.JointExact
import Tests.Upper.Packet.Windows
import Tests.Upper.Payments.Columns.ColumnDelivery
import Tests.Upper.Contours.TierWalk
import Tests.Support.Shared.Refuses

namespace JointTests
open Joint Sharded PayPack ContourParts GlobalCheck

variable {x : Input} {C : Columns} {d : Directory} {cap : ℕ} {ns : List ℕ}

theorem indexedCode (i j : Fin 23714) (y : Input) (D : Columns)
    (_packet : Paid y C i) (_columns : Paid x D i) (_index : Paid x C j)
    (h : Bundle x C d cap ns) : Paid x C i := by
  refuses exact _packet
  refuses exact _columns
  refuses exact _index
  exact h.shared.codes i

theorem indexedJoin (y : Input) (D : Columns) (other : Directory) (ms : List ℕ)
    (_packet : Shared y C d cap ns) (_columns : Shared x D d cap ns)
    (_directory : Shared x C other cap ns) (_plan : Shared x C d cap ms)
    (_masks : Complete y mask 96) (_short : Complete x mask 95)
    (h : Bundle x C d cap ns) : Bundle x C d cap ns := by
  refuses exact { h with shared := _packet }
  refuses exact { h with shared := _columns }
  refuses exact { h with shared := _directory }
  refuses exact { h with shared := _plan }
  refuses exact { h with masks := _masks }
  refuses exact { h with masks := _short }
  exact { h with shared := h.shared, masks := h.masks }

theorem swappedChain (y : Input) (other : Directory) (h : Shared x C d cap ns)
    (_path : PacketReceipts y d cap ns) (_other : PacketReceipts x other cap ns)
    (_seeds : Complete y PayShard.starts 6) (_base : Complete y PayShard.foundation
      (PayShard.pieces x.data.n)) : Shared x C d cap ns := by
  refuses exact { h with path := _path }
  refuses exact { h with path := _other }
  refuses exact { h with seeds := _seeds }
  refuses exact { h with base := _base }
  exact { h with path := h.path, seeds := h.seeds, base := h.base }

theorem mixedSources (y : Input) (D : Columns) (h : Shared x C d cap ns)
    (_fromY : Checked y C) (_fromD : Checked x D) (_foreign : ∀ i, Paid x D i) :
    Shared x C d cap ns := by
  refuses exact { h with source := _fromY }
  refuses exact { h with source := _fromD }
  refuses exact { h with codes := _foreign }
  exact { h with source := h.source, codes := h.codes }

theorem brokenLastCache
    (bad : C.lab 6918 ≠ mix C.thin offset C.phiThin (x.data.label 6918)) :
    ¬ Bundle x C d cap ns :=
  fun h => PayPackedClient.corruptLastLabel x C bad h.shared.payment

theorem wrongOnes (bad : onesOK 480 x.data.n C.wide ≠ true ∨
    onesOK 152 x.data.n C.thin ≠ true) : ¬ Bundle x C d cap ns := by
  intro h
  exact bad.elim (fun no => no h.shared.source.1.1) (fun no => no h.shared.source.1.2)

theorem staleColumn (j : Fin 26)
    (bad : C.psi j ≠ tree 480 gapOffset x.data.n x.data.n
      (fun k => extend (psiAt x.data.e x.data.q (payBook x.data)) k j)) :
    ¬ Bundle x C d cap ns :=
  fun h => PayPackedClient.stalePsi x C j bad h.shared.source

theorem shortPayment
    (bad : checkAt C x ⟨23713,by decide⟩ ≠ true) : ¬ Bundle x C d cap ns :=
  fun h => bad (h.shared.codes _).success

theorem shortSeed
    (bad : PayShard.seedAt x.data.d x.data.p (PayShard.code ⟨23713,by decide⟩) ≠ true) :
    ¬ Bundle x C d cap ns := by
  intro h
  have final := (h.shared.seeds 5 (by decide)).success
  exact bad (((window_iff _).mp final).2 ⟨23713,by decide⟩ (by decide))

theorem shortBase (j : ℕ) (last : PayShard.pieces x.data.n = j+1)
    (bad : PayShard.foundation x j ≠ true) : ¬ Bundle x C d cap ns :=
  fun h => bad (h.shared.base j (by omega)).success

theorem lastFive (bad : key x 127 ≠ true ∨ mask x 95 ≠ true ∨ block x 95 ≠ true ∨
    dest x 95 ≠ true ∨ label x 1 ≠ true) : ¬ Bundle x C d cap ns := by
  intro h
  rcases bad with a | a | a | a | a
  · exact a (h.keys _ (by decide)).success
  · exact a (h.masks _ (by decide)).success
  · exact a (h.blocks _ (by decide)).success
  · exact a (h.copies _ (by decide)).success
  exact a (h.labels _ (by decide)).success

theorem maskedOut (zero : x.data.p.use 392347 = 0) :
    Sharded.row x ⟨392347,by decide⟩ = true ∧ ¬ Bundle x C d cap ns := by
  have bad := ShardControls.zeroLastMask x zero
  exact ⟨bad.1,fun h => bad.2 (h.masks 95 (by decide)).success⟩

theorem droppedChunk (len : ns.sum ≠ (Folded.Order.order x.data.tree).length) :
    ¬ Bundle x C d cap ns :=
  fun h => len ((planIff.mp ⟨d,h⟩).2.2.1)

theorem emptyChunk (zero : 0 ∈ ns) : ¬ Bundle x C d cap ns :=
  fun h => (Nat.lt_irrefl 0) (((planIff.mp ⟨d,h⟩).2.2.2 0 zero).1)

theorem noRoom (i : Fin 23714) (bad : spaceAt C x i ≠ true) : ¬ Bundle x C d cap ns :=
  fun h => bad (h.shared.limits.2 i)

/-- Cancellation can make every scalar field zero while the sufficient bound fails. -/
theorem cancellation (t : ℕ) (o a : ℤ) (big : Packed.base t ≤ |a| + |a|) :
    let p := minus (constant o a) (constant o a)
    0 ≤ a - a ∧ p.1 = 0 ∧ sign p.1 (Packed.base t * o) = true ∧
      PayPack.test t o p ≠ true := by
  dsimp only [minus,constant]
  refine ⟨by simp,sub_self _,?_,?_⟩
  · simp [sign]
  exact fun h => big.not_gt (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)

theorem finalSpan (D : Columns) (first : Span x C 0 23713)
    (_gap : Span x C 0 23712) (_other : Span x D 23713 23714)
    (last : Span x C 23713 23714) : Span x C 0 23714 := by
  refuses exact adjacent _gap last
  refuses exact adjacent first _other
  exact adjacent first last

open Folded.Order

theorem rootMask (t : Bool) (bad :
    let P := (x.data.tiers t).pack
    Fused.maskedWord P.a (Folded.Order.width P) P.root ≠ true) : ¬ Bundle x C d cap ns := by
  intro h
  have p := h.shared.packed t
  rw [Fused.packed,decide_eq_true_eq] at p
  exact bad (of_decide_eq_true p.1).2.2.2

theorem closeMask (t : Bool) (s : Contour.State) (bad :
    let P := (x.data.tiers t).pack
    Fused.maskedWord P.a (P.w*7) (P.close s (expected (book x.data) s)) ≠ true) :
    ¬ Bundle x C d cap ns := by
  intro h
  have valid := Fused.validated x h.shared.path
  have inputs := (Fused.originalChecks x.data.e (x.data.tiers t) valid (h.shared.packed t)).1
  exact bad (((Fused.inputs_split _ _ _).mp inputs).2 s (cover valid s))

theorem staleCheckpoint (t : Bool) (i : Fin x.data.n) (v : ℕ)
    (mem : let D := x.data.tiers t
           (Scan.init x.data.e i,v) ∈ trace x.data.tree (fun _ => D.pack.root) (next8 D.pack))
    (diff : v ≠ (x.data.tiers t).word i) : ¬ Bundle x C d cap ns := by
  intro h
  have p := h.shared.packed t
  rw [Fused.packed,decide_eq_true_eq] at p
  exact FusedTests.stale _ _ _ _ _ _ i v mem diff p.2.2.2.2.2.2

end JointTests
