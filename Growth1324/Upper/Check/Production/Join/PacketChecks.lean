import Growth1324.Upper.Check.Production.Join.TableEquations
import Growth1324.Upper.Check.Production.Join.CopyRecords
import Growth1324.Upper.Check.Production.Join.BasisField
import Growth1324.Upper.Check.Contours.Production.Windows.AllWindows
import Growth1324.Upper.Check.SiteWalk.Residual.AllSites
import Growth1324.Upper.Check.Payments.Sites.PacketFields
import Growth1324.Upper.Check.Keys.Production.Fields.FinalJoin

/-! `Checks` of the one real packet, with six inputs as arguments.

`Open` lists these inputs. Five of them are fields of `PacketJoin.Checks` at the packet `real Y`.
`checks` fills all other fields. Presence of the stored records is another statement. -/

namespace RealTables
open PacketJoin Assembly Sharded PayTab PayOrig
open Graph.Binding Graph.Binding.KeyPack

/-- The stacks between the windows of both walks. No stack is stored. -/
noncomputable abbrev stackAt : Bool → ℕ → TierWalk.Cursor :=
  RealPacket.cuts (RealPacket.whole Y)

/-- **The six open inputs** of `Checks (real Y) stackAt`. Five of the six are fields as they stand
there. `pieces` stands for two fields, `keys` and `seed`: `PriceKey.Supplied` holds the scans of all
128 key pieces, and both fields follow from it. -/
structure Open : Prop where
  /-- One test for each of 392348 rows. -/
  rows : ∀ b, b < 392348 → Decode.rowOK (real Y).files b = true
  /-- The fields `keys` and `seed`. -/
  pieces : PriceKey.Supplied Y
  /-- The 78 columns, two unit words and the count. The field `packed` is proved from it. -/
  columns : PaySite.pre (input (real Y)) (cache (real Y)) (real Y).columns = true
  /-- One run for each of 23714 codes. -/
  runs : ∀ i, run (real Y).columns (labelWord (real Y)) (bank (real Y)).graph (book (real Y))
    (PayShard.code i) = true
  /-- 5 windows for each tier, over one basis. -/
  extra : ∀ t, ∀ j : Fin 5, window (ExtraZ.siteOK SiteIndex.numbering (q (real Y))
    (basis (real Y) t) 40) j.val = true
  /-- One run for each window of each job. -/
  ranges : ∀ t j, ∀ k, k < BoundaryParts.count
    (RowSource.extent (Gauge.bundle (packet (real Y))) t j) →
      PayBranch.run (Gauge.bundle (packet (real Y))) (cache (real Y)) t j k = true

/-- All stored sizes of the thin columns are those of the basis rule. -/
theorem thin_sizes : ∀ j, (PayOrig.columns.phiThin j).2 = PriceBasis.size j := by
  decide +kernel

theorem cells : Cells (real Y) := PacketFields.cells cell_inputs

/-- The field `walks`, from the unchanged windows of `PaySites` through `Supplied`. -/
theorem walks (j : Fin 5) :
    window (walkOK (input (real Y)) (cache (real Y))) j.val = true :=
  walks_blocks supplied (by have := j.isLt; omega)
    (PaySites.five (p := PaySites.Blocks (PaySites.walkBlock PaySites.bank)) PaySites.walk0
      PaySites.walk1 PaySites.walk2 PaySites.walk3 PaySites.walk4 j.val j.isLt)

/-- What the walk modules prove, at `real Y`: the contour, both ends of both walks and all 186
windows. -/
theorem walk_fields : ContourParts.Receipts (bank (real Y)).book (real Y).tree (dir (real Y))
      (real Y).cc (real Y).ns ∧ 0 < (real Y).cap ∧
    (∀ t, stackAt t 0 = TierWalk.startStack (input (real Y)) t) ∧
    (∀ t, stackAt t (steps (real Y)) = []) ∧
    ∀ t j, j < steps (real Y) → TierWalk.lightWindow (input (real Y)) t (real Y).stateCount
      (real Y).cap j (stackAt t j) = some (stackAt t (j+1)) := by
  rw [form]
  exact ⟨RealPacket.path (RealPacket.whole Y),RealPacket.pos (RealPacket.whole Y),
    RealPacket.first (RealPacket.whole Y),RealPacket.last (RealPacket.whole Y),RealPacket.step Y⟩

/-- **`Checks (real Y) stackAt` for the one `Y`.** Every field that is not in `Open` is proved. -/
theorem checks (o : Open) : Checks (real Y) stackAt where
  size := Nat.le_refl _
  rows := o.rows
  keys := PriceKey.keys_field o.pieces.scans
  seed := PriceKey.seed_field o.pieces.one (PriceKey.small_store o.pieces.scans).2
  path := walk_fields.1
  pos := walk_fields.2.1
  cells := cells
  walks := walks
  columns := o.columns
  base := PaySites.base_field label_row
  runs := o.runs
  header := PacketFields.header head_inputs
  sites := PacketFields.sites Y
  packed := packed cells o.columns thin_sizes
  extra := o.extra
  ranges := o.ranges
  first := walk_fields.2.2.1
  last := walk_fields.2.2.2.1
  step := walk_fields.2.2.2.2
  sides := SharedRead.real_sides Y
  copy := SharedRead.real_copy Y
  destinations := SharedRead.real_destinations Y (copy_files real_files)
  labels := SharedRead.real_labels Y (label_files real_files)

/-- Five inputs are fields of `Checks`. Only `pieces` asks for more than its two fields say. -/
theorem needed (s : PriceKey.Supplied Y) (k : Checks (real Y) stackAt) : Open :=
  ⟨k.rows,s,k.columns,k.runs,k.extra,k.ranges⟩

/-- The conclusion of the upper bound under the six open inputs. It is a condition and no
result, as long as `Open` is an argument. -/
theorem bound_of_open (o : Open) : StanleyWilf.Bound 12 := real_bound (checks o)

end RealTables
