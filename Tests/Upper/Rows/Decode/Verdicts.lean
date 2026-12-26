import Growth1324.Upper.Check.Rows.Decode.BankDecoder
import Tests.Upper.Rows.Decode.Refusals

/-! The synthetic verdicts on the production definitions, at the scalars of the layout and at
both ranks. `B` is whatever the row files do not supply. The main row verdicts use the
results of `Tests.Upper.Rows.Decode.AcceptedRows` and `Tests.Upper.Rows.Decode.Refusals`, with local tier and mask checks. -/
namespace Decode.Controls
open BatchZ BatchZ.Bank Graph.Binding

def four : Addr := ⟨4,by decide⟩
def five : Addr := ⟨5,by decide⟩

variable (B : Rest) (one oct : ℕ → ℕ)

/-! ### Accepted -/

/-- Rank 12, from bytes to the production test. -/
theorem coarse_batch :
    batchWord (reads sample B) (store sample one oct) true [four] = true :=
  (row_ok sample B four rfl coarse_row).1
/-- Rank 14. -/
theorem fine_batch :
    batchWord (reads sample B) (store sample one oct) false [five] = true :=
  (row_ok sample B five rfl fine_row).1

/-- Both rows through the bank interface, each with its own literal. -/
theorem bank_rows (i : Addr) (h : i = four ∨ i = five) :
    check (reader sample) (ownBank sample (source sample B).p (store sample one oct)) i = true ∧
      Tie (reader sample) (ownBank sample (source sample B).p (store sample one oct))
        (source sample B).p (store sample one oct) i := by
  have ok : rowOK sample i.val = true := by
    rcases h with rfl | rfl
    · exact coarse_row
    · exact fine_row
  exact ⟨own_check B rfl ok,tie_own _ (rowOK_served ok)⟩

/-- The graph test accepts both rows too. -/
theorem graph_rows (b : ℕ) (h : b = 4 ∨ b = 5) :
    Mask.blockOK (source sample B).d (source sample B).p (source sample B).strict b = true := by
  refine served_block (by decide) ?_ B
  rcases h with rfl | rfl
  · exact rowOK_served coarse_row
  · exact rowOK_served fine_row

/-! ### Refused -/

/-- A refused read refuses the first half, under the same coefficients. -/
theorem first_false {F : Files} {t : Bool} {b : ℕ} (e : F.maps = sample.maps)
    (a : alike t (tablesOf sample t) (tablesL t) = true) (up : tierE (edge F b) = t)
    (bad : readsAt (rowsOf F) b = false) :
    RowLeaf.before (tierOf F t) (rowsOf F) b (rowWord F b) = false := by
  have same : Alike t (tablesOf F t) (tablesL t) := by
    rw [tables_same e t]
    exact alike_iff.mp a
  rw [← tier_with F t,first_congr same]
  unfold readsAt at bad
  have u : (rowsOf F).up b = t := up
  rw [u] at bad
  unfold RowLeaf.before
  simp only [P9Leaf.force_eq,RowLeaf.forceZ_eq]
  rw [u]
  refine Eq.trans (congrArg (and _) bad) (Bool.and_false _)

/-- **Without the copy, production refuses the coarse row.** -/
theorem batch_no_copy :
    batchWord (reads uncopied B) (store uncopied one oct) true [four] = false := by
  have up : tierE (edge uncopied four.val) = true := by decide +kernel
  have byte : useE (edge uncopied four.val) < 256 := by decide +kernel
  rw [coarse_word uncopied B four rfl up byte,
    first_false (F := uncopied) (b := four.val) (t := true) rfl coarse_tables up
      copy_missing.2.2.2]
  rfl

/-- The same for a coarse row that reads a label. -/
theorem batch_coarse_label :
    batchWord (reads labelled B) (store labelled one oct) true [four] = false := by
  have up : tierE (edge labelled four.val) = true := by decide +kernel
  have byte : useE (edge labelled four.val) < 256 := by decide +kernel
  rw [coarse_word labelled B four rfl up byte,
    first_false (F := labelled) (b := four.val) (t := true) rfl coarse_tables up
      coarse_label.2.2]
  rfl

/-- **A blank foreign header leaves no tie, in either tier and for any bank.** -/
theorem blank_untied (p : Mask.Plan) (S : KeyPack.Store) (bank : Entries Payload) (i : Addr)
    (h : i = four ∨ i = five) : ¬ Tie (reader blank) bank p S i := by
  intro t
  have sv := ((tie_iff p bank).mp t).1
  rcases h with rfl | rfl
  · exact Bool.false_ne_true (header_missing_refused.2.1.symm.trans sv)
  · exact Bool.false_ne_true (header_missing_refused.1.symm.trans sv)

/-! ### Constants, for any packet -/

section
variable {n : ℕ} {D : Assembly.Tier n} {d : BlockZ.Data D} {L : ReadZ.Layout D}
  {C : BlockZ.TablesZ D} {V : ReadZ.Words D} {P : Coefficient.Policy} {T : RowLeaf.Tier}

/-- No tier is tied to a negative cap, on outputs, inputs or reads. -/
theorem cap_signs (h : RowLeaf.Tied T D d L C V P) :
    0 ≤ C.wc ∧ 0 ≤ V.wc ∧ (∀ c, 0 ≤ C.cap c) := by
  refine ⟨h.cap ▸ Int.natCast_nonneg _,h.cv ▸ Int.natCast_nonneg _,fun c => ?_⟩
  rcases c with c | (_ | l)
  · exact h.cx c ▸ Int.natCast_nonneg _
  · exact h.cg ▸ Int.natCast_nonneg _
  · exact h.cb l ▸ Int.natCast_nonneg _
end

/-- The other rank is not tied. -/
theorem rank_untied (F : Files) (t : Bool) : ¬ RowLeaf.Tied { tierOf F t with m := rankOf (!t) }
    ((input F B).data.tiers t) ((blocks F B).data t) ((reads F B).layout t)
    ((blocks F B).constants t) ((reads F B).words t) ((input F B).policy t) := by
  intro h
  have e : rankOf (!t) = rankOf t := h.m
  exact absurd e ((by decide : ∀ t, rankOf (!t) ≠ rankOf t) t)

/-- The read mode is the packed one in both tiers. -/
theorem mode_packed (F : Files) (t : Bool) : (reads F B).mode t = true := rfl

#print axioms coarse_batch
#print axioms fine_batch
#print axioms bank_rows
#print axioms graph_rows
#print axioms batch_no_copy
#print axioms batch_coarse_label
#print axioms blank_untied
#print axioms cap_signs
#print axioms rank_untied
#print axioms mode_packed
end Decode.Controls
