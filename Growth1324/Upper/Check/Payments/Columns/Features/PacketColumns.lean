import Growth1324.Upper.Check.Payments.Columns.Features.AllColumns
import Growth1324.Upper.Check.Payments.Columns.Features.LabelCount
import Growth1324.Upper.Check.Payments.Columns.Features.UnitWords
import Growth1324.Upper.Check.Production.RealTables

/-! The feature columns, the unit words and the count as conjuncts of `PaySite.pre` for the packet.

Two equations of tables are used: `X.columns = PayOrig.columns`, and `X.φ = Tables.phi`, which
holds by definition for `PacketJoin.real Y`. Only the 26 free-gap columns stay a premise. -/
namespace FeatureColumns
open PacketJoin PayPack

/-- The feature that the payment reads is the entry of the packet's only feature table. -/
theorem signed_phi (X : PacketJoin.Tables) (i : Fin 16796) (j : Fin 26) :
    PayTab.signed (input X) (cache X) i j = TableCodec.phi X.φ i.val j.val := by
  change ((((PayTab.Tab.fill (PacketJoin.features X) 15 0).get [] 15 i.val)[j.val]?.getD 0 : ℕ) :
    ℤ) - 2^42 = _
  rw [PayTab.Tab.read,ite_eq_left (by have := i.isLt; omega),Nat.zero_add]
  unfold PacketJoin.features TableCodec.natRow
  rw [List.getElem?_map,List.getElem?_range j.isLt]
  rfl

/-- The 26 free-gap columns of a packet, the only part of `PaySite.pre` that is left. -/
def GapColumns (X : PacketJoin.Tables) : Prop :=
  ∀ j : Fin 26, PayShift.column 480 gapOffset (PaySite.psi (input X) (cache X)) X.columns.psi j =
    true

section
variable {X : PacketJoin.Tables} (features : X.φ = _root_.Tables.phi)
  (words : X.columns = PayOrig.columns)
include features words

/-- The 26 feature columns at stride 152 over all 16,796 sites, assuming both table equalities. -/
theorem thin_columns (j : Fin 26) :
    PayShift.column 152 offset (PayTab.signed (input X) (cache X)) X.columns.phiThin j = true := by
  rw [words]
  exact (columns (fun i j => by rw [signed_phi,features]; rfl) j).1

/-- The 26 feature columns at stride 480 over all 16,796 sites, assuming both table equalities. -/
theorem wide_columns (j : Fin 26) :
    PayShift.column 480 offset (PayTab.signed (input X) (cache X)) X.columns.phiWide j = true := by
  rw [words]
  exact (columns (fun i j => by rw [signed_phi,features]; rfl) j).2

/-- When the feature and column tables agree with the stored tables, the `columns` check is equivalent to checking the 26 free-gap columns. -/
theorem pre_iff : PaySite.pre (input X) (cache X) X.columns = true ↔ GapColumns X := by
  have thin := thin_columns features words
  have wide := wide_columns features words
  have one480 : PayShift.ones 480 16796 X.columns.wide = true := by rw [words]; exact wide_unit
  have one152 : PayShift.ones 152 16796 X.columns.thin = true := by rw [words]; exact thin_unit
  simp only [PaySite.pre,PayShare.group,Bool.and_eq_true,PayCheck.all_sites]
  constructor
  · rintro ⟨_,_,_,gap,_⟩
    exact gap
  · intro gap
    exact ⟨⟨one480,one152⟩,wide,thin,gap,count_ok⟩

end

/-- The real packet reads the table `Tables.phi`, whatever `Y` holds. -/
theorem real_features (Y : PacketJoin.Tables) : (real Y).φ = _root_.Tables.phi := rfl

/-- The same for the real packet. The only equation left is that of its columns. -/
theorem real_pre_iff {Y : PacketJoin.Tables} (words : (real Y).columns = PayOrig.columns) :
    PaySite.pre (input (real Y)) (cache (real Y)) (real Y).columns = true ↔ GapColumns (real Y) :=
  pre_iff (X := real Y) rfl words

/-- For the real packet with `PayOrig.columns`, the 26 free-gap checks give `PaySite.pre`. -/
theorem real_pre {Y : PacketJoin.Tables} (words : (real Y).columns = PayOrig.columns)
    (gaps : ∀ j : Fin 26, PayShift.column 480 gapOffset
      (PaySite.psi (input (real Y)) (cache (real Y))) (real Y).columns.psi j = true) :
    PaySite.pre (input (real Y)) (cache (real Y)) (real Y).columns = true :=
  (real_pre_iff words).mpr gaps

theorem real_thin {Y : PacketJoin.Tables} (words : (real Y).columns = PayOrig.columns)
    (j : Fin 26) :
    PayShift.column 152 offset (PayTab.signed (input (real Y)) (cache (real Y)))
      (real Y).columns.phiThin j = true := thin_columns (X := real Y) rfl words j

theorem real_wide {Y : PacketJoin.Tables} (words : (real Y).columns = PayOrig.columns)
    (j : Fin 26) :
    PayShift.column 480 offset (PayTab.signed (input (real Y)) (cache (real Y)))
      (real Y).columns.phiWide j = true := wide_columns (X := real Y) rfl words j

/-- Given the two table equalities, each thin or wide feature column records its largest absolute feature. -/
theorem packet_sizes {X : PacketJoin.Tables} (features : X.φ = _root_.Tables.phi)
    (words : X.columns = PayOrig.columns) (j : Fin 26) :
    (X.columns.phiThin j).2 = PayBlocks.peak 16796 (fun i => TableCodec.phi X.φ i j.val) ∧
      (X.columns.phiWide j).2 = PayBlocks.peak 16796 (fun i => TableCodec.phi X.φ i j.val) := by
  rw [words,features]
  exact sizes_eq j

end FeatureColumns
