import Growth1324.Upper.Check.Payments.Columns.Gap.AllRows
import Growth1324.Upper.Check.Payments.Columns.Gap.SameFeatures
import Growth1324.Upper.Check.Payments.Columns.Gap.SizesReached
import Growth1324.Upper.Check.Production.IntegerTables

/-! All 26 free-gap columns of a packet with the real features, columns and walks. The equations
of its rows and walks with the checked tables are proved here and are not premises. -/

namespace GapColumns
open PayPack PacketJoin

variable {X : PacketJoin.Tables}

/-- The cached row of a site is the checked feature row. -/
theorem rowAt_eq (hφ : X.φ = _root_.Tables.phi) (i : Fin 16796) :
    PayTab.rowAt (input X) (cache X) i = GapReal.row i := by
  change (PayTab.Tab.fill (PacketJoin.features X) 15 0).get [] 15 i.val = GapReal.row i
  rw [PayTab.Tab.read,ite_eq_left (by have := i.isLt; omega),Nat.zero_add,row_eq,
    PacketJoin.features,hφ]

/-- The cached walk of a site is the checked walk. -/
theorem walkAt_eq (hw : X.walks = GapReal.walkT) (i : Fin 16796) :
    PayTab.walkAt (input X) (cache X) i = GapReal.path i := by
  change X.walks.get ⟨i,Vector.replicate 11 (i,0)⟩ 15 i.val = GapReal.path i
  rw [hw]
  rfl

/-- **The 26 free-gap columns.** Features, columns and walks are the real tables. The other tables
of `X` do not matter. -/
theorem packet_gaps (hφ : X.φ = _root_.Tables.phi) (hc : X.columns = PayOrig.columns)
    (hw : X.walks = GapReal.walkT) (j : Fin 26) :
    PayShift.column 480 gapOffset (PaySite.psi (input X) (cache X)) X.columns.psi j = true := by
  rw [hc]
  obtain ⟨k,hk,hit⟩ := peak_site j
  refine GapRow.packet_column (input X) (cache X) PayOrig.columns j
    [(16796,(PayOrig.columns.psi j).2)] (G := stored gapWords) (fun i => ?_)
    (parts_of_good all_sites hk hit (size_pos j)) (joins j)
  have z := (all_sites i (Nat.zero_le _) i.isLt).1
  exact (congrArg₂ (fun r w => GapRow.rowOK (n := 16796) r i w (stored gapWords i.val))
    (funext fun i => rowAt_eq hφ i) (walkAt_eq hw i)).trans z

/-- Any other word or size is refused for the same packet. -/
theorem only_cell (hφ : X.φ = _root_.Tables.phi) (hc : X.columns = PayOrig.columns)
    (hw : X.walks = GapReal.walkT) (j : Fin 26) (c : PayPack.Cell)
    (other : c ≠ PayOrig.columns.psi j) :
    PayShift.column 480 gapOffset (PaySite.psi (input X) (cache X)) (fun _ => c) j = false := by
  have z := packet_gaps hφ hc hw j
  rw [hc,PayShift.column,PayShift.source,decide_eq_true_eq] at z
  rw [PayShift.column,PayShift.source,decide_eq_false_iff_not]
  exact fun h => other (h.1.trans z.1.symm)

end GapColumns
