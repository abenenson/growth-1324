module

public import Growth1324.Lower.Finite.Labels.KeptRows
public import Growth1324.Lower.Data.LabelTree.KeptCounts
public import Growth1324.Lower.Data.Labels.Part000
public import Growth1324.Lower.Data.Labels.Part001
public import Growth1324.Lower.Data.Labels.Part002
public import Growth1324.Lower.Data.Labels.Part003
public import Growth1324.Lower.Data.Labels.Part004
public import Growth1324.Lower.Data.Labels.Part005
public import Growth1324.Lower.Data.Labels.Part006
public import Growth1324.Lower.Data.Labels.Part007
public import Growth1324.Lower.Data.Labels.Part008
public import Growth1324.Lower.Data.Labels.Part009
public import Growth1324.Lower.Data.Labels.Part010
public import Growth1324.Lower.Data.Labels.Part011
public import Growth1324.Lower.Data.Labels.Part012
public import Growth1324.Lower.Data.Labels.Part013
public import Growth1324.Lower.Data.Labels.Part014

/-! # The kept rows of the 60000 labels

The promotion pointers are read from the stored labels. 14743 labels have a row, the empty one included.
This is checked once and holds for every site. -/
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real
open MenuData

/-- One word of the stored labels, 32 labels for each. -/
def menuAt (q : ℕ) : ℕ :=
  ([menu0,menu1,menu2,menu3,menu4,menu5,menu6,menu7,menu8,menu9,menu10,menu11,menu12,menu13,menu14].getD
    (q/128) fun _ ↦ 0) (q%128)

/-- The three pointers of a label: without its last root, the children of that root, and the promotion. -/
def pointer (j i : ℕ) : ℕ := Matched.force (i/32) fun q ↦ Matched.field (menuAt q) 16 (3*(i%32)+j)

def page (l : List ℕ) (i : ℕ) : ℕ := Matched.force (i/512) fun q ↦ Matched.field (l.getD q 0) 16 (i%512)

/-- The one index for all sites. -/
def index : KeptIndex := ⟨60000,pointer 2,page slots⟩

/-! ## The walks, 4096 labels at a time -/

theorem rows0 : index.scan (page firsts) 4096 0 0 = some 2527 := by decide +kernel
theorem rows1 : index.scan (page firsts) 4096 4096 2527 = some 4509 := by decide +kernel
theorem rows2 : index.scan (page firsts) 4096 8192 4509 = some 4895 := by decide +kernel
theorem rows3 : index.scan (page firsts) 4096 12288 4895 = some 6435 := by decide +kernel
theorem rows4 : index.scan (page firsts) 4096 16384 6435 = some 7366 := by decide +kernel
theorem rows5 : index.scan (page firsts) 4096 20480 7366 = some 7603 := by decide +kernel
theorem rows6 : index.scan (page firsts) 4096 24576 7603 = some 8733 := by decide +kernel
theorem rows7 : index.scan (page firsts) 4096 28672 8733 = some 10144 := by decide +kernel
theorem rows8 : index.scan (page firsts) 4096 32768 10144 = some 10246 := by decide +kernel
theorem rows9 : index.scan (page firsts) 4096 36864 10246 = some 10699 := by decide +kernel
theorem rows10 : index.scan (page firsts) 4096 40960 10699 = some 11975 := by decide +kernel
theorem rows11 : index.scan (page firsts) 4096 45056 11975 = some 12230 := by decide +kernel
theorem rows12 : index.scan (page firsts) 4096 49152 12230 = some 13508 := by decide +kernel
theorem rows13 : index.scan (page firsts) 4096 53248 13508 = some 14154 := by decide +kernel
theorem rows14 : index.scan (page firsts) 2656 57344 14154 = some 14743 := by decide +kernel

theorem down0 : index.cover 4096 0 = true := by decide +kernel
theorem down1 : index.cover 4096 4096 = true := by decide +kernel
theorem down2 : index.cover 4096 8192 = true := by decide +kernel
theorem down3 : index.cover 4096 12288 = true := by decide +kernel
theorem down4 : index.cover 4096 16384 = true := by decide +kernel
theorem down5 : index.cover 4096 20480 = true := by decide +kernel
theorem down6 : index.cover 4096 24576 = true := by decide +kernel
theorem down7 : index.cover 4096 28672 = true := by decide +kernel
theorem down8 : index.cover 4096 32768 = true := by decide +kernel
theorem down9 : index.cover 4096 36864 = true := by decide +kernel
theorem down10 : index.cover 4096 40960 = true := by decide +kernel
theorem down11 : index.cover 4096 45056 = true := by decide +kernel
theorem down12 : index.cover 4096 49152 = true := by decide +kernel
theorem down13 : index.cover 4096 53248 = true := by decide +kernel
theorem down14 : index.cover 2656 57344 = true := by decide +kernel

theorem links0 : index.links (pointer 0) (pointer 1) 4096 0 = true := by decide +kernel
theorem links1 : index.links (pointer 0) (pointer 1) 4096 4096 = true := by decide +kernel
theorem links2 : index.links (pointer 0) (pointer 1) 4096 8192 = true := by decide +kernel
theorem links3 : index.links (pointer 0) (pointer 1) 4096 12288 = true := by decide +kernel
theorem links4 : index.links (pointer 0) (pointer 1) 4096 16384 = true := by decide +kernel
theorem links5 : index.links (pointer 0) (pointer 1) 4096 20480 = true := by decide +kernel
theorem links6 : index.links (pointer 0) (pointer 1) 4096 24576 = true := by decide +kernel
theorem links7 : index.links (pointer 0) (pointer 1) 4096 28672 = true := by decide +kernel
theorem links8 : index.links (pointer 0) (pointer 1) 4096 32768 = true := by decide +kernel
theorem links9 : index.links (pointer 0) (pointer 1) 4096 36864 = true := by decide +kernel
theorem links10 : index.links (pointer 0) (pointer 1) 4096 40960 = true := by decide +kernel
theorem links11 : index.links (pointer 0) (pointer 1) 4096 45056 = true := by decide +kernel
theorem links12 : index.links (pointer 0) (pointer 1) 4096 49152 = true := by decide +kernel
theorem links13 : index.links (pointer 0) (pointer 1) 4096 53248 = true := by decide +kernel
theorem links14 : index.links (pointer 0) (pointer 1) 2656 57344 = true := by decide +kernel

theorem rows_all : index.scan (page firsts) index.size 0 0 = some 14743 := by
  have h :=
    KeptIndex.scan_trans rows0 (KeptIndex.scan_trans rows1 (KeptIndex.scan_trans rows2
      (KeptIndex.scan_trans rows3 (KeptIndex.scan_trans rows4 (KeptIndex.scan_trans rows5
      (KeptIndex.scan_trans rows6 (KeptIndex.scan_trans rows7 (KeptIndex.scan_trans rows8
      (KeptIndex.scan_trans rows9 (KeptIndex.scan_trans rows10 (KeptIndex.scan_trans rows11
      (KeptIndex.scan_trans rows12 (KeptIndex.scan_trans rows13 rows14)))))))))))))
  exact h

theorem down_all : index.cover index.size 0 = true := by
  have h :=
    KeptIndex.cover_trans down0 (KeptIndex.cover_trans down1 (KeptIndex.cover_trans down2
      (KeptIndex.cover_trans down3 (KeptIndex.cover_trans down4 (KeptIndex.cover_trans down5
      (KeptIndex.cover_trans down6 (KeptIndex.cover_trans down7 (KeptIndex.cover_trans down8
      (KeptIndex.cover_trans down9 (KeptIndex.cover_trans down10 (KeptIndex.cover_trans down11
      (KeptIndex.cover_trans down12 (KeptIndex.cover_trans down13 down14)))))))))))))
  exact h

theorem links_all : index.links (pointer 0) (pointer 1) index.size 0 = true := by
  have h :=
    KeptIndex.links_trans links0 (KeptIndex.links_trans links1 (KeptIndex.links_trans links2
      (KeptIndex.links_trans links3 (KeptIndex.links_trans links4 (KeptIndex.links_trans links5
      (KeptIndex.links_trans links6 (KeptIndex.links_trans links7 (KeptIndex.links_trans links8
      (KeptIndex.links_trans links9 (KeptIndex.links_trans links10 (KeptIndex.links_trans links11
      (KeptIndex.links_trans links12 (KeptIndex.links_trans links13 links14)))))))))))))
  exact h

/-! ## The certificate -/

theorem zero_kept : index.slot 0 ≠ 0 := by decide +kernel

/-- The index is the empty label with the image of the promotion pointers, in the order of the labels. -/
theorem index_law : index.Law 14743 := KeptIndex.law_of rows_all down_all zero_kept

/-- **14743 rows**, the empty label's included. -/
theorem rows_count : index.targets.length = 14743 := index_law.length

/-- If each row has five numbers, the column of kept rows has 73715 numbers. -/
theorem words_count {full : ℕ → List ℤ} (five : ∀ i < 60000, (full i).length = 5) :
    (index.targets.flatMap full).length = 73715 := index_law.words five

/-- The pointers are `promote` for every list of labels that is stored in this way. -/
theorem pointer_promotes {label : ℕ → Forest} (zero : label 0 = .nil)
    (step : ∀ i, 0 < i → i < 60000 →
      label i = (label (pointer 0 i)).join (.node (label (pointer 1 i)) .nil)) {i : ℕ} (pos : 0 < i)
    (hi : i < 60000) : promote (label i) = label (pointer 2 i) :=
  KeptIndex.promote_drop (t := index) zero step links_all pos hi

end Domino.Motif.Bind.Rule.Real
