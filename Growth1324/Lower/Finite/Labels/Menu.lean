module

public import Growth1324.Lower.Finite.Labels.Presence
public import Growth1324.Lower.Markers.Cells.SourceCells

/-! # The menu of the 60000 labels

`menu` is the `Menu` over which both halves of the bound are stated, for the labels that `Real.label` reads. The
set of labels is never evaluated. `forall_label` turns a statement about all labels of the menu into one about the
places below 60000, and `forall_places` does this for ranges of places that are tested one by one.

* `closed` is the third pointer (`label_promotes`).
* `internal` needs no table of gaps: the gaps of a label are those of its first part, that part itself, and the
  gaps of the children of its last root. This includes the first gap, which is empty.
* A label has at most 18 vertices, because the keys increase and the last key has 18 digits.
* `cut_pages` gives the pages of labels for any division of the places into consecutive ranges. -/
@[expose] public section
namespace Domino.Motif
open Forest

/-- The gaps of a forest with one more root: those before, the forest before that root, and those below it. -/
theorem Context.gaps_root (p c : Forest) :
    Context.gaps (p.join (.node c .nil)) = Context.gaps p++p::Context.gaps c := by
  rw [Context.gaps_join]
  simp only [Context.scan,List.map_cons,List.append_nil]
  rw [Context.forget .nil c false]
  rfl

namespace Bind.Rule.Real
open Checker Checker.Direct Checker.Direct.Cuts Eight.Trajectory

/-! ## Pointers of a label -/

/-- The two parts of a label stand before it. -/
theorem parts_lt {i : ℕ} (pos : 0 < i) (hi : i < 60000) : pointer 0 i < i ∧ pointer 1 i < i :=
  back_of_up names_up i pos hi

theorem drop_lt {i : ℕ} (pos : 0 < i) (hi : i < 60000) : pointer 2 i < 60000 := index_law.inside i pos hi

theorem label_one : label 1 = .node .nil .nil := by
  rw [label_step 1 (by decide) (by decide),one_leaf.1,one_leaf.2]
  rfl

/-- Only the first label is empty. -/
theorem label_nil {i : ℕ} (hi : i < 60000) : label i = .nil ↔ i = 0 :=
  ⟨fun e ↦ label_apart i hi 0 (by decide) (e.trans label_zero.symm),fun e ↦ e ▸ label_zero⟩

theorem gaps_step {i : ℕ} (pos : 0 < i) (hi : i < 60000) : Context.gaps (label i) =
    Context.gaps (label (pointer 0 i))++label (pointer 0 i)::Context.gaps (label (pointer 1 i)) := by
  rw [label_step i pos hi,Context.gaps_root]

/-- **Every gap of a label is an earlier label**, the empty first gap included. -/
theorem label_gaps {i : ℕ} (hi : i < 60000) : ∀ g ∈ Context.gaps (label i), ∃ j < i, label j = g := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro g hg
    rcases i.eq_zero_or_pos with rfl|pos
    · simp [label_zero,Context.gaps,Context.trace,Context.scan] at hg
    obtain ⟨a,b⟩ := parts_lt pos hi
    rw [gaps_step pos hi,List.mem_append,List.mem_cons] at hg
    rcases hg with h|rfl|h
    · obtain ⟨j,l,e⟩ := ih _ a (a.trans hi) g h
      exact ⟨j,l.trans a,e⟩
    · exact ⟨_,a,rfl⟩
    obtain ⟨j,l,e⟩ := ih _ b (b.trans hi) g h
    exact ⟨j,l.trans b,e⟩

/-! ## The number of vertices -/

theorem key_pos {i : ℕ} (hi : i < 60000) : 0 < key i := by
  rcases i.eq_zero_or_pos with rfl|pos
  · exact Nat.one_pos
  exact (Nat.zero_le _).trans_lt (PickTable.mono (t := names) names_up pos hi)

theorem key_le {i j : ℕ} (ij : i ≤ j) (hj : j < 60000) : key i ≤ key j := by
  rcases ij.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (PickTable.mono (t := names) names_up lt hj).le

/-- The key shows the number of vertices. -/
theorem label_size {i : ℕ} (hi : i < 60000) : nodes (label i) = (key i).log2/5 := by
  have h : codeKey (widths (label i)) = some (key i) := labelAt_key names_up hi
  rw [codeKey,Bool.cond_eq_ite] at h
  split at h
  · rw [← Option.some.inj h,rawKey_size (label_small hi)]
  contradiction

/-- **Labels stand in the order of their size.** -/
theorem size_le {i j : ℕ} (ij : i ≤ j) (hj : j < 60000) : nodes (label i) ≤ nodes (label j) := by
  rw [label_size (ij.trans_lt hj),label_size hj]
  refine Nat.div_le_div_right ?_
  have a := key_pos (ij.trans_lt hj)
  have b := key_pos hj
  exact (Nat.le_log2 b.ne').mpr (((Nat.le_log2 a.ne').mp le_rfl).trans (key_le ij hj))

private theorem last_size : (key 59999).log2/5 = 18 := by decide +kernel

/-- **No label has more than 18 vertices**, and the last one has 18. -/
theorem label_nodes {i : ℕ} (hi : i < 60000) : nodes (label i) ≤ 18 := by
  have h := size_le (show i ≤ 59999 by omega) (by decide)
  rwa [label_size (show 59999 < 60000 by decide),last_size] at h

theorem last_nodes : nodes (label 59999) = 18 := by rw [label_size (by decide),last_size]

/-! ## The menu -/

/-- The labels with places from `a` up to and without `b`. -/
def labelsIn (a b : ℕ) : Finset Forest := (Finset.Ico a b).image label

theorem mem_in {a b : ℕ} {f : Forest} : f ∈ labelsIn a b ↔ ∃ i, a ≤ i ∧ i < b ∧ label i = f := by
  simp only [labelsIn,Finset.mem_image,Finset.mem_Ico,and_assoc]

/-- **The menu.** -/
noncomputable def menu : Menu where
  labels := (Finset.range 60000).image label
  empty := Finset.mem_image.mpr ⟨0,by simp,label_zero⟩
  singleton := Finset.mem_image.mpr ⟨1,by simp,label_one⟩
  closed f hf := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
    rcases i.eq_zero_or_pos with rfl|pos
    · exact hf
    have lt := Finset.mem_range.mp hi
    exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (drop_lt pos lt),(label_promotes pos lt).symm⟩
  internal f hf g hg := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
    have lt := Finset.mem_range.mp hi
    obtain ⟨j,hj,e⟩ := label_gaps lt g hg
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (hj.trans lt),e⟩

/-- A label of the menu is a label at a place. -/
theorem mem_menu {f : Forest} : f ∈ menu.labels ↔ ∃ i < 60000, label i = f := by
  change f ∈ (Finset.range 60000).image label ↔ _
  simp only [Finset.mem_image,Finset.mem_range]

theorem label_mem {i : ℕ} (hi : i < 60000) : label i ∈ menu.labels := mem_menu.mpr ⟨i,hi,rfl⟩

theorem menu_card : menu.labels.card = 60000 := by
  change ((Finset.range 60000).image label).card = _
  rw [Finset.card_image_of_injOn fun i hi j hj e ↦ label_apart i (Finset.mem_range.mp hi) j
    (Finset.mem_range.mp hj) e,Finset.card_range]

/-! ## All labels from all places -/

/-- **A test of all labels is a test of all places.** -/
theorem forall_label {Q : Forest → Prop} : (∀ f ∈ menu.labels, Q f) ↔ ∀ i < 60000, Q (label i) :=
  ⟨fun h i hi ↦ h _ (label_mem hi),fun h f hf ↦ by
    obtain ⟨i,hi,rfl⟩ := mem_menu.mp hf
    exact h i hi⟩

/-- The same for the nonempty labels. -/
theorem forall_nonempty {Q : Forest → Prop} :
    (∀ f ∈ menu.labels, f ≠ .nil → Q f) ↔ ∀ i, 0 < i → i < 60000 → Q (label i) := by
  rw [forall_label]
  exact ⟨fun h i pos hi ↦ h i hi fun e ↦ pos.ne' ((label_nil hi).mp e),
    fun h i hi ne ↦ h i (Nat.pos_of_ne_zero fun e ↦ ne ((label_nil hi).mpr e)) hi⟩

/-- A property of the places from `a` up to and without `b`. Ranges are put together with `Places.trans`. -/
def Places (Q : ℕ → Prop) (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → Q i

theorem Places.trans {Q : ℕ → Prop} {a b c : ℕ} (h : Places Q a b) (u : Places Q b c) : Places Q a c :=
  fun i l r ↦ (lt_or_ge i b).elim (h i l) fun g ↦ u i g r

/-- Consecutive ranges `cut k` to `cut (k+1)`, for all `k` below `n`. -/
theorem Places.join {Q : ℕ → Prop} {cut : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, Places Q (cut k) (cut (k+1))) :
    Places Q (cut 0) (cut n) := by
  induction n with
  | zero => exact fun i l r ↦ absurd (l.trans_lt r) (lt_irrefl _)
  | succ n ih => exact (ih fun k hk ↦ h k (hk.trans n.lt_succ_self)).trans (h n n.lt_succ_self)

/-- A place between the first and the last cut lies between two neighboring cuts. -/
theorem between {cut : ℕ → ℕ} {i n : ℕ} (l : cut 0 ≤ i) (r : i < cut n) : ∃ k < n, cut k ≤ i ∧ i < cut (k+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases lt_or_ge i (cut n) with h|h
    · obtain ⟨k,hk,w⟩ := ih h
      exact ⟨k,hk.trans n.lt_succ_self,w⟩
    exact ⟨n,n.lt_succ_self,h,r⟩

/-- **All labels from ranges of places.** -/
theorem forall_places {Q : Forest → Prop} : (∀ f ∈ menu.labels, Q f) ↔ Places (fun i ↦ Q (label i)) 0 60000 :=
  forall_label.trans ⟨fun h i _ ↦ h i,fun h i ↦ h i (Nat.zero_le _)⟩

theorem nonempty_places {Q : Forest → Prop} :
    (∀ f ∈ menu.labels, f ≠ .nil → Q f) ↔ Places (fun i ↦ Q (label i)) 1 60000 := forall_nonempty

/-- The labels of a range of places. -/
theorem forall_in {Q : Forest → Prop} {a b : ℕ} :
    (∀ f ∈ labelsIn a b, Q f) ↔ Places (fun i ↦ Q (label i)) a b :=
  ⟨fun h i l r ↦ h _ (mem_in.mpr ⟨i,l,r,rfl⟩),fun h f hf ↦ by
    obtain ⟨i,l,r,rfl⟩ := mem_in.mp hf
    exact h i l r⟩

/-- **No label of the menu has more than 18 vertices.** -/
theorem menu_nodes : ∀ f ∈ menu.labels, nodes f ≤ 18 := forall_label.mpr fun _ hi ↦ label_nodes hi

/-- **The code map of the reader is the code of a site**, as the record asks for it. -/
theorem menu_codes : ∀ f ∈ menu.labels, widths f = Context.code f := fun f _ ↦ widths_code f

/-! ## Pages of labels -/

/-- The nonempty labels have the places from 1 on. -/
theorem menu_erase : menu.labels.erase .nil = labelsIn 1 60000 := by
  ext f
  rw [Finset.mem_erase,mem_menu,mem_in]
  constructor
  · rintro ⟨ne,i,hi,rfl⟩
    exact ⟨i,Nat.pos_of_ne_zero fun e ↦ ne ((label_nil hi).mpr e),hi,rfl⟩
  · rintro ⟨i,pos,hi,rfl⟩
    exact ⟨fun e ↦ (Nat.pos_iff_ne_zero.mp pos) ((label_nil hi).mp e),i,hi,rfl⟩

/-- **Pages of labels.** Any increasing list of cuts from 1 to 60000 divides the nonempty labels into disjoint
pages of consecutive places. -/
theorem cut_pages {cut : ℕ → ℕ} {n : ℕ} (first : cut 0 = 1) (last : cut n = 60000)
    (up : ∀ k < n, cut k ≤ cut (k+1)) :
    Pages (menu.labels.erase .nil) (Finset.range n) fun k ↦ labelsIn (cut k) (cut (k+1)) := by
  have mono {a b : ℕ} (ab : a ≤ b) (hb : b ≤ n) : cut a ≤ cut b := by
    induction b with
    | zero => rw [Nat.le_zero.mp ab]
    | succ b ih =>
      rcases ab.eq_or_lt with rfl|lt
      · exact le_rfl
      exact (ih (Nat.lt_succ_iff.mp lt) (by omega)).trans (up b (by omega))
  refine ⟨?_,fun a ha b hb ne ↦ ?_⟩
  · rw [menu_erase]
    ext f
    rw [Finset.mem_biUnion,mem_in]
    constructor
    · rintro ⟨i,pos,hi,rfl⟩
      obtain ⟨k,kn,l,r⟩ := between (cut := cut) (by omega) (show i < cut n by omega)
      exact ⟨k,Finset.mem_range.mpr kn,mem_in.mpr ⟨i,l,r,rfl⟩⟩
    · rintro ⟨k,hk,hf⟩
      obtain ⟨i,l,r,rfl⟩ := mem_in.mp hf
      have kn := Finset.mem_range.mp hk
      have a := mono (Nat.zero_le k) kn.le
      have b := mono (show k+1 ≤ n from kn) le_rfl
      exact ⟨i,by omega,by omega,rfl⟩
  · refine Finset.disjoint_left.mpr fun f hf hg ↦ ?_
    obtain ⟨i,l,r,rfl⟩ := mem_in.mp hf
    obtain ⟨j,l',r',e⟩ := mem_in.mp hg
    have an := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    have bn := Finset.mem_range.mp (Finset.mem_coe.mp hb)
    have top (k : ℕ) (hk : k < n) : cut (k+1) ≤ 60000 := by
      have m := mono (show k+1 ≤ n from hk) le_rfl
      omega
    have ij := label_apart j (r'.trans_le (top b bn)) i (r.trans_le (top a an)) e
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · have m := mono (show a+1 ≤ b from h) bn.le
      omega
    have m := mono (show b+1 ≤ a from h) an.le
    omega

/-- Page `k` begins at `min (1+w*k) 60000`. A start at 60000 leaves an empty page. -/
def pageCut (w k : ℕ) : ℕ := min (1+w*k) 60000

/-- **Pages of at most `w` consecutive nonempty labels.** The final page may be short or empty. -/
theorem menu_pages {w : ℕ} (pos : 0 < w) : Pages (menu.labels.erase .nil) (Finset.range (59999/w+1))
    fun k ↦ labelsIn (pageCut w k) (pageCut w (k+1)) := by
  refine cut_pages (by simp [pageCut]) ?_ fun k _ ↦ ?_
  · have h := Nat.lt_mul_div_succ 59999 pos
    exact min_eq_right (by omega)
  · have h : w*k ≤ w*(k+1) := Nat.mul_le_mul_left w (Nat.le_succ k)
    simp only [pageCut]
    omega

/-- Pages that begin at multiples of `w`, as the words of the stored labels do. Only the first page is one label
shorter at its start, since place zero is excluded. The final page is also capped at 60000. -/
def wordCut (w k : ℕ) : ℕ := max 1 (min (w*k) 60000)

theorem word_pages {w : ℕ} (pos : 0 < w) : Pages (menu.labels.erase .nil) (Finset.range (59999/w+1))
    fun k ↦ labelsIn (wordCut w k) (wordCut w (k+1)) := by
  refine cut_pages (by simp [wordCut]) ?_ fun k _ ↦ ?_
  · have h := Nat.lt_mul_div_succ 59999 pos
    simp only [wordCut]
    omega
  · have h : w*k ≤ w*(k+1) := Nat.mul_le_mul_left w (Nat.le_succ k)
    simp only [wordCut]
    omega

/-- The labels of a range as a list, in order. -/
def listIn (a b : ℕ) : List Forest := (List.range' a (b-a)).map label

theorem list_finset (a b : ℕ) : (listIn a b).toFinset = labelsIn a b := by
  ext f
  rw [List.mem_toFinset,mem_in,listIn,List.mem_map]
  simp only [List.mem_range'_1]
  exact ⟨fun ⟨i,h,e⟩ ↦ ⟨i,h.1,by omega,e⟩,fun ⟨i,l,r,e⟩ ↦ ⟨i,⟨l,by omega⟩,e⟩⟩

theorem list_nodup {a b : ℕ} (hb : b ≤ 60000) : (listIn a b).Nodup := by
  refine List.Nodup.map_on (fun i hi j hj e ↦ ?_) List.nodup_range'
  rw [List.mem_range'_1] at hi hj
  exact label_apart i (by omega) j (by omega) e

end Bind.Rule.Real
end Domino.Motif
