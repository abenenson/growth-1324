module

public import Growth1324.Lower.Finite.Labels.KeptRows
public import Tests.Lower.Walks.Rules

/-! # Controls for the kept rows

The nine synthetic labels of `Tests.Lower.Walks.Rules` in the order by length and digits. Four of them have
a row: the empty label and three promotions. Indexes with a missing, an aliased, an extra or an exchanged
row are refused by the walks, and no other choice of witnesses can save them, since their law is false. -/
@[expose] public section
namespace Domino.Motif.Bind.Rule.Test
open Finset Forest Checker Checker.Direct Checker.Direct.Cuts

/-! ## Nine labels, four rows -/

def nine : List Forest := [.nil,leaves 1,tower 2,leaves 2,tower 3,stem 2,.node (leaves 1) (leaves 1),side 2,
  leaves 3]

def nineKeys : List ℕ := [1,33,1026,1058,32771,32803,32835,33795,33859]

/-- Places of the forest without its last root, of that root's children, and of the promotion. -/
def lefts : List ℕ := [0,0,0,1,0,0,2,1,3]
def kidss : List ℕ := [0,0,1,0,2,3,0,1,0]
def downs : List ℕ := [0,0,1,1,2,3,3,2,3]

def small4 (slots : List ℕ) : KeptIndex := ⟨9,fun i ↦ downs.getD i 0,fun i ↦ slots.getD i 0⟩
def four : KeptIndex := small4 [1,2,3,4,0,0,0,0,0]
def firsts : ℕ → ℕ := fun k ↦ [0,2,4,5].getD k 0

theorem four_law : four.Law 4 :=
  KeptIndex.law_of (first := firsts) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem four_targets : four.targets = [0,1,2,3] ∧ four.targets.length = 4 := by decide +kernel

/-- The pointers are the promotion, by the walk and by evaluation. -/
theorem nine_links : four.links (fun i ↦ lefts.getD i 0) (fun i ↦ kidss.getD i 0) 9 0 = true := by
  decide +kernel

def label (i : ℕ) : Forest := nine.getD i .nil

private theorem stored : ∀ i ∈ Finset.Ico 1 9,
    label i = (label (lefts.getD i 0)).join (.node (label (kidss.getD i 0)) .nil) := by decide +kernel

theorem nine_promotes {i : ℕ} (pos : 0 < i) (hi : i < 9) : promote (label i) = label (downs.getD i 0) :=
  KeptIndex.promote_drop (t := four) rfl (fun i a b ↦ stored i (mem_Ico.mpr ⟨a,b⟩)) nine_links pos hi

/-- The labels with a row, as forests. -/
theorem nine_image {i : ℕ} (hi : i < 9) :
    four.slot i ≠ 0 ↔ i = 0 ∨ ∃ j, 0 < j ∧ j < 9 ∧ promote (label j) = label i :=
  four_law.image (t := four) (by decide +kernel) (fun _ pos lt ↦ nine_promotes pos lt) hi

/-! ## The place of a label -/

def names : PickTable ℕ := ⟨9,4,fun i ↦ nineKeys.getD i 0,id⟩

private theorem rising : ∀ i ∈ range 8, names.key i < names.key (i+1) := by decide +kernel

theorem nine_place {i : ℕ} (hi : i < 9) : placeBy names wide (label i) = some i :=
  placeBy_label (names := names) (fun i h ↦ rising i (mem_range.mpr (Nat.lt_of_succ_lt_succ h))) (by decide) (fun _ _ ↦ rfl) (by decide +kernel) hi

/-- A label outside the list has no place. The digit guard holds here too: `(0,34)` is not `(1,2)`. -/
theorem place_refused : placeBy names wide (leaves 4) = none ∧ placeBy names wide (tower 4) = none ∧
    names.find [0,34] = none ∧ names.find [1,2] = some 3 ∧ rawKey [0,34] = names.key 3 := by decide +kernel

/-! ## A site read from one column -/

/-- Four rows of five numbers, 64 bits for each. The first row is the empty label's. -/
def column : ℕ := pack ([0,1,2,3].flatMap fun i ↦
  if i = 0 then (List.range 5).map fun d ↦ (empty d).toNat
  else (((pickOf rows (wide (label i))).getD []).map Int.toNat))

def site : FloorTable := four.floors chain rates zero (placeBy names wide) (word64 column)

theorem column_ok : KeptIndex.lengthOk column 20 = true := by decide +kernel

/-- The same table as the one with a row looked up by its label. -/
theorem site_same : ∀ f ∈ demo.labels, ∀ d ∈ range 5,
    site.lower f d = floors.lower f d ∧ ∀ b : Bool, site.slack b f d = floors.slack b f d := by
  decide +kernel

/-- `FloorLaw` as it stands, tested on the table that is read. -/
theorem site_floor : FloorLaw demo site := by decide +kernel

/-- The empty label has its own row, which is not `z`. -/
theorem empty_row : (∀ b : Bool, ∀ d ∈ range 5, site.slack b .nil d = site.lower .nil d) ∧
    site.lower .nil 0 = 150000000000001 ∧ chain.z 0 = 100000000000001 ∧
    site.lower .nil 4 = 600000000000009 ∧ chain.z 4 = 500000000000009 := by decide +kernel

/-- Labels without a row use their own two slacks. -/
theorem own_minimum : ∀ i ∈ Finset.Ico 4 9, ∀ d ∈ range 5,
    four.rowAt (placeBy names wide) (word64 column) (label i) = none ∧
    site.lower (label i) d = min (site.slack false (label i) d) (site.slack true (label i) d) := by
  intro i hi d hd
  have h : placeBy names wide (label i) = some i := nine_place (mem_Ico.mp hi).2
  refine ⟨four_law.silent (mem_Ico.mp hi).2 h ?_,?_⟩
  · rw [← four_law.exact i (mem_Ico.mp hi).2]
    revert i
    decide +kernel
  revert d i
  decide +kernel

/-! ## Damaged indexes -/

/-- No row for the label `12`, to which three others promote. -/
def missing : KeptIndex := small4 [1,2,3,0,0,0,0,0,0]
/-- The labels `02` and `12` read the same row. -/
def aliased : KeptIndex := small4 [1,2,3,3,0,0,0,0,0]
/-- A fifth row for the label `003`, to which nothing promotes. -/
def extra : KeptIndex := small4 [1,2,3,4,5,0,0,0,0]
/-- The rows of `02` and `12` are exchanged. -/
def swapped : KeptIndex := small4 [1,2,4,3,0,0,0,0,0]
/-- The numbers leave out row 2. -/
def gapped : KeptIndex := small4 [1,2,4,5,0,0,0,0,0]
/-- The empty label has no row. -/
def bare : KeptIndex := small4 [0,1,2,3,0,0,0,0,0]

theorem walks_refused :
    missing.cover 9 0 = false ∧ aliased.scan firsts 9 0 0 = none ∧ swapped.scan firsts 9 0 0 = none ∧
    gapped.scan firsts 9 0 0 = none ∧ bare.slot 0 = 0 ∧
    ∀ j ∈ range 9, extra.scan (fun k ↦ if k = 4 then j else firsts k) 9 0 0 = none := by decide +kernel

theorem missing_refused (n : ℕ) : ¬missing.Law n := fun h ↦
  absurd ((h.exact 3 (by decide)).mpr (.inr ⟨5,by decide,by decide,rfl⟩)) (by decide)

theorem aliased_refused (n : ℕ) : ¬aliased.Law n := fun h ↦
  absurd (h.apart (i := 2) (j := 3) (by decide) (by decide) (by decide) rfl) (by decide)

theorem extra_refused (n : ℕ) : ¬extra.Law n := fun h ↦ by
  have none : ∀ j ∈ range 9, extra.drop j ≠ 4 := by decide +kernel
  rcases (h.exact 4 (by decide)).mp (by decide) with e|⟨j,_,lt,e⟩
  · contradiction
  exact none j (mem_range.mpr lt) e

theorem swapped_refused (n : ℕ) : ¬swapped.Law n := fun h ↦
  absurd (h.order 2 (by decide) (by decide)) (by decide +kernel)

/-- The number of rows is part of the law. -/
theorem count_refused : ¬four.Law 3 ∧ ¬four.Law 5 :=
  ⟨fun h ↦ absurd (four_law.total.symm.trans h.total) (by decide),
    fun h ↦ absurd (four_law.total.symm.trans h.total) (by decide)⟩

/-- A pointer to the wrong promotion, and one to the wrong children. -/
theorem links_refused :
    ({four with drop := fun i ↦ [0,0,1,1,2,2,3,2,3].getD i 0} : KeptIndex).links
      (fun i ↦ lefts.getD i 0) (fun i ↦ kidss.getD i 0) 9 0 = false ∧
    four.links (fun i ↦ lefts.getD i 0) (fun i ↦ [0,0,1,0,1,3,0,1,0].getD i 0) 9 0 = false := by
  decide +kernel

/-! ## Damaged columns -/

/-- One row too few, one extra high word, and a shift by one word. -/
theorem lengths_refused :
    KeptIndex.lengthOk (column%2^(64*15)) 20 = false ∧
    KeptIndex.lengthOk (column+2^(64*20)*2313702614982128) 20 = false ∧
    KeptIndex.lengthOk (column*2^64) 20 = false := by decide +kernel

/-- The index with a missing row, on the column that fits it, violates `FloorLaw`. So does a column whose rows
have moved by one place, or whose row for `12` repeats the one for `02`. -/
theorem sites_refused :
    ¬FloorLaw demo (missing.floors chain rates zero (placeBy names wide) (word64 (column%2^(64*15)))) ∧
    ¬FloorLaw demo (four.floors chain rates zero (placeBy names wide) (word64 (column/2^(64*5)))) ∧
    ¬FloorLaw demo (aliased.floors chain rates zero (placeBy names wide) (word64 column)) := by
  decide +kernel

end Domino.Motif.Bind.Rule.Test
