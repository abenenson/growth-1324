module

public import Growth1324.Lower.Data.Facts.Labels.Part000
public import Growth1324.Lower.Data.Facts.Labels.Part001
public import Growth1324.Lower.Data.Facts.Labels.Part002
public import Growth1324.Lower.Data.Facts.Labels.Part003
public import Growth1324.Lower.Data.Facts.Labels.Part004
public import Growth1324.Lower.Data.Facts.Labels.Part005
public import Growth1324.Lower.Data.Facts.Labels.Part006
public import Growth1324.Lower.Data.Facts.Labels.Part007
public import Growth1324.Lower.Data.Facts.Labels.Part008
public import Growth1324.Lower.Data.Facts.Labels.Part009
public import Growth1324.Lower.Data.Facts.Labels.Part010
public import Growth1324.Lower.Data.Facts.Labels.Part011
public import Growth1324.Lower.Data.Facts.Labels.Part012
public import Growth1324.Lower.Data.Facts.Labels.Part013
public import Growth1324.Lower.Data.Facts.Labels.Part014

/-! # What the walks over the 60000 labels give

The fifteen walks are put together at the ends of the parts. The keys increase over the whole list, so the labels are
stored by their pointers, differ from each other and are found at their own places. With these premises filled in, the
promotion pointers and the index of kept rows of `Growth1324.Lower.Finite.Labels.KeptCounts` speak about forests. -/
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real
open Forest Checker Checker.Direct Checker.Direct.Cuts

/-! ## One increasing list -/

theorem rising_all : Rising key 0 59999 :=
  rising0.trans <| rising1.trans <| rising2.trans <| rising3.trans <| rising4.trans <| rising5.trans <|
  rising6.trans <| rising7.trans <| rising8.trans <| rising9.trans <| rising10.trans <| rising11.trans <|
  rising12.trans <| rising13.trans rising14

/-- **The keys increase over all labels.** -/
theorem names_up : ∀ i, i+1 < 60000 → key i < key (i+1) := fun i h ↦
  rising_all i (Nat.zero_le _) (by omega)

/-- The step from the last label of each part to the first label of the next one. -/
theorem parts_up : ∀ k < 14, key (4096*k+4095) < key (4096*k+4096) := fun k h ↦
  names_up (4096*k+4095) (by omega)

/-! ## The labels -/

theorem label_zero : label 0 = .nil := rfl

/-- **The labels are stored by the pointers**, across the parts too. -/
theorem label_step : ∀ i, 0 < i → i < 60000 →
    label i = (label (pointer 0 i)).join (.node (label (pointer 1 i)) .nil) := fun _ pos hi ↦
  labelAt_step (back_of_up names_up) pos hi

/-- **Different places hold different labels.** -/
theorem label_apart : ∀ i < 60000, ∀ j < 60000, label i = label j → i = j := fun _ hi _ hj e ↦
  labelAt_inj names_up hi hj e

/-- Every label has fewer than 32 vertices, so every digit is below 32. -/
theorem label_small {i : ℕ} (hi : i < 60000) : nodes (label i) < 32 := labelAt_small names_up hi

/-- **The key at a place is the key of the code of that label**, guard included. -/
theorem label_key {i : ℕ} (hi : i < 60000) : codeKey (Context.code (label i)) = some (names.key i) := by
  rw [← widths_code]
  exact labelAt_key names_up hi

/-! ## Lookups -/

/-- Each label is found at its own place, for the code map of any site. -/
theorem label_place {read : Forest → Code} (same : ∀ i < 60000, read (label i) = Context.code (label i))
    {i : ℕ} (hi : i < 60000) : placeBy names read (label i) = some i :=
  placeBy_labelAt names_up (by decide) same hi

/-- **Each label is found at its own place**, for the code map that can be evaluated. -/
theorem label_found {i : ℕ} (hi : i < 60000) : placeBy names widths (label i) = some i :=
  label_place (fun j _ ↦ widths_code (label j)) hi

/-- Whatever is found has the code of the label at that place. -/
theorem found_label {f : Forest} {i : ℕ} (h : placeBy names widths f = some i) :
    i < 60000 ∧ widths f = widths (label i) := by
  obtain ⟨hi,k⟩ := placeBy_only (names := names) (fun _ _ ↦ rfl) h
  exact ⟨hi,codeKey_inj k (labelAt_key names_up hi)⟩

theorem names_law : names.Law codes id := keyTable_law names_up (by decide)

/-- **The first hit.** For every code the bisection returns what a search through the 60000 codes from the
first one on returns, and nothing if the code is not there. -/
theorem first_hit (p : Code) : names.find p = pickOf codes p := names_law.find_eq p

/-- **The empty label comes first**, is found there and has the first kept row. -/
theorem empty_first : label 0 = .nil ∧ placeBy names widths .nil = some 0 ∧ index.slot 0 = 1 :=
  ⟨rfl,label_found (i := 0) (by decide),by decide +kernel⟩

/-! ## The kept rows as forests -/

/-- **The third pointer is the promotion.** -/
theorem label_promotes {i : ℕ} (pos : 0 < i) (hi : i < 60000) : promote (label i) = label (pointer 2 i) :=
  pointer_promotes label_zero label_step pos hi

/-- **A label has a kept row exactly if it is empty or the promotion of a nonempty label.** -/
theorem label_kept {i : ℕ} (hi : i < 60000) :
    index.slot i ≠ 0 ↔ i = 0 ∨ ∃ j, 0 < j ∧ j < 60000 ∧ promote (label j) = label i :=
  index_law.image (t := index) (label := label) label_apart (fun _ pos lt ↦ label_promotes pos lt) hi

/-- **The kept rows belong to 14743 different forests.** -/
theorem kept_forests : (index.targets.map label).Nodup ∧ (index.targets.map label).length = 14743 := by
  refine ⟨?_,by rw [List.length_map]; exact rows_count⟩
  refine List.Nodup.map_on (fun i hi j hj e ↦ ?_) (KeptIndex.targets_sorted.imp fun l ↦ l.ne)
  exact label_apart i (index_law.mem.mp hi).1 j (index_law.mem.mp hj).1 e

/-- The first of these forests is the empty one. -/
theorem kept_first : (index.targets.map label)[0]? = some .nil := by
  have h := index_law.position (i := 0) (by decide) zero_kept
  rw [empty_first.2.2] at h
  have h : index.targets[0]? = some 0 := h
  rw [List.getElem?_map,h]
  rfl

/-- Each of the 14743 rows belongs to a label that is empty or a promotion. -/
theorem kept_used {k : ℕ} (hk : k < 14743) : ∃ i < 60000, index.slot i = k+1 ∧
    (i = 0 ∨ ∃ j, 0 < j ∧ j < 60000 ∧ promote (label j) = label i) := by
  obtain ⟨i,hi,_,e⟩ := index_law.used hk
  exact ⟨i,hi,e,(label_kept hi).mp (by rw [e]; exact Nat.succ_ne_zero k)⟩

end Domino.Motif.Bind.Rule.Real
