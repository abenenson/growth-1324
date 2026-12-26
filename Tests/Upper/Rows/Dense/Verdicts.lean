import Tests.Upper.Rows.Dense.Premises
import Tests.Upper.Rows.Dense.CoarseFirstHalf
import Tests.Upper.Rows.Dense.CoarseSecondHalf
import Tests.Upper.Rows.Dense.FineFirstHalf
import Tests.Upper.Rows.Dense.FineSecondHalf
import Tests.Upper.Rows.Dense.FineWords

/-! The control verdicts, carried to the production definitions by the equalities.

`BatchZ.batchWord`, `beforeWord` and `stores` are not evaluated here. Each verdict below is a
light verdict of the control modules rewritten along `packet_batch`, `packet_before` or
`packet_stores`. Coarse first. -/
namespace RowLeaf.Controls
open P9Leaf (fld)

noncomputable section

theorem fits_packet {T : Bool → Tier} (z : ∀ t, (T t).z = (tiers t).z) (m : ∀ t, 0 < (T t).m)
    (e : ∀ t, 10 ≤ (T t).e) (cv : ∀ t, (T t).cv < 2^55) : Packable T 56 where
  k := fun t => by
    rw [z t]
    cases t <;> decide
  m := m
  e := e
  out := fun t => by
    rw [z t]
    cases t <;> rfl
  cv := cv

theorem sample_ready : Packable tiers 56 :=
  fits_packet (fun _ => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sample_width (t : Bool) : rows.width t = (tiers t).z.w := by cases t <;> rfl

def four : BatchZ.Addr := ⟨4,by decide⟩
def five : BatchZ.Addr := ⟨5,by decide⟩

/-! ### Accepted -/

theorem batch_coarse : BatchZ.batchWord (reads sample_ready rows) (store rows) true [four] =
    true := by
  refine (packet_batch sample_ready sample_width four (by decide)).trans ?_
  change (first (tiers true) rows 4 && signed coarseSize coarse) = true
  rw [coarse_first,coarse_signed]
  rfl

/-- Not evaluated. An accepted leaf gives the signed test of the whole row. -/
theorem fine_signed : signed fineSize fine = true := (leaf_signed fine_leaf).1

theorem batch_fine :BatchZ.batchWord (reads sample_ready rows) (store rows) false [five] =
    true := by
  refine (packet_batch sample_ready sample_width five (by decide)).trans ?_
  change (first (tiers false) rows 5 && signed fineSize fine) = true
  rw [fine_first,fine_signed]
  rfl

/-! ### Refused -/

/-- For packable tiers with matching widths and a byte-sized use mask, first-half failure rejects a singleton batch. -/
theorem refused {T : Bool → Tier} {wo : ℕ} (h : Packable T wo) {R : Rows}
    (hw : ∀ t, R.width t = (T t).z.w) (i : BatchZ.Addr) (byte : R.use i.val < 256)
    (no : first (T (R.up i.val)) R i.val = false) :
    BatchZ.batchWord (reads h R) (store R) (R.up i.val) [i] = false := by
  rw [packet_batch h hw i byte,row]
  exact congrArg (· && _) no

/-- A missing copied label is `none` in the packet, and the coarse row is refused. -/
theorem batch_no_label : BatchZ.batchWord
    (reads sample_ready { rows with tag := fun _ => 0 }) (store { rows with tag := fun _ => 0 })
    true [four] = false :=
  refused (R := { rows with tag := fun _ => 0 }) sample_ready sample_width four
    (show 255 < 256 by decide) coarse_no_label

/-- A missing copy of a fine output, likewise. -/
theorem batch_no_copy : BatchZ.batchWord
    (reads sample_ready { rows with copy := fun _ => 0 })
    (store { rows with copy := fun _ => 0 }) true [four] = false :=
  refused (R := { rows with copy := fun _ => 0 }) sample_ready sample_width four
    (show 255 < 256 by decide) coarse_no_copy

theorem batch_fine_no_label : BatchZ.batchWord
    (reads sample_ready { rows with label := fun _ => 0 })
    (store { rows with label := fun _ => 0 }) false [five] = false :=
  refused (R := { rows with label := fun _ => 0 }) sample_ready sample_width five
    (show 255 < 256 by decide) fine_no_label

/-- The production store test refuses a coarse output with a nonzero pinned field, here
field 12 of slot 0 of row 4. -/
def pinnedRows : Rows :=
  { rows with out := fun a => if a = 32 then rows.out 32 + 2^672 else rows.out a }
theorem pinned_signed : signed coarseSize (rowOf (tiers true) pinnedRows 4) = false := by
  decide +kernel
theorem stores_pinned : BatchZ.stores _ ((blocks sample_ready pinnedRows).data true)
    ((reads sample_ready pinnedRows).layout true) ((blocks sample_ready pinnedRows).constants true)
    ((source sample_ready pinnedRows).policy true)
    (fun _ : Fin 1 => BatchZ.load (blocks sample_ready pinnedRows) true four)
    (GlobalCheck.payBook (source sample_ready pinnedRows).data)
    (source sample_ready pinnedRows).data.p (fun _ => four) = false :=
  (packet_stores sample_ready (R := pinnedRows) sample_width (i := four) rfl
    (show 255 < 256 by decide)).trans pinned_signed

#print axioms batch_coarse
#print axioms batch_fine
#print axioms refused
#print axioms batch_no_label
#print axioms batch_no_copy
#print axioms batch_fine_no_label
#print axioms stores_pinned
end
end RowLeaf.Controls
