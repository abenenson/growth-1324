module

public import Growth1324.Lower.Finite.Bills.PaidLabels
public import Tests.Lower.Bills.FirstPage

/-! # Refusals on the store of all labels

The page of 64 labels has the full set. Here are the changes that only the whole store can show: its first, a middle
and its last label, the last page, and the edges of its banks. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.BillTest.Store
open Checker Checker.Direct Rule PackedSite SiteWords SiteWords.Real
open _root_.Domino.Motif.Bind.BillTest.Real (seedWord unitAt trade)
noncomputable section

/-- The payments with the word of one label changed. -/
def after (j : ℕ) (f : ℕ → ℕ) : BillLanes :=
  lanesOf (fun i ↦ bif Nat.beq i j then (bills.find i).map f else bills.find i) fees.find seedWord

def rowOk (W : BillLanes) (j : ℕ) : Bool := lanesOk W rows 1 j

/-- Labels at both ends of the store and at the edges of its files. -/
def edges : List ℕ := [0,511,512,2047,2048,4095,4096,30000,57343,57344,59392,59648]

/-- What `sharp` says about one label. Each label is evaluated in a theorem of its own. -/
abbrev Sharp (j : ℕ) : Prop := rowOk (after j id) j = true ∧
    (∀ a ∈ [0,41,79], rowOk (after j (· + unitAt a 0)) j = false ∧ rowOk (after j (· - unitAt a 104)) j = false) ∧
    rowOk (after j (trade 0 79)) j = false ∧
    rowOk (lanesOf (fun i ↦ bif Nat.beq i j then none else bills.find i) fees.find seedWord) j = false ∧
    rowOk (lanesOf bills.find (fun q ↦ bif Nat.beq q (cell j).source then none else fees.find q) seedWord) j = false

theorem sharp0 : Sharp 0 := by decide +kernel
theorem sharp511 : Sharp 511 := by decide +kernel
theorem sharp512 : Sharp 512 := by decide +kernel
theorem sharp2047 : Sharp 2047 := by decide +kernel
theorem sharp2048 : Sharp 2048 := by decide +kernel
theorem sharp4095 : Sharp 4095 := by decide +kernel
theorem sharp4096 : Sharp 4096 := by decide +kernel
theorem sharp30000 : Sharp 30000 := by decide +kernel
theorem sharp57343 : Sharp 57343 := by decide +kernel
theorem sharp57344 : Sharp 57344 := by decide +kernel
theorem sharp59392 : Sharp 59392 := by decide +kernel
theorem sharp59648 : Sharp 59648 := by decide +kernel

/-- **One unit** in the first, a middle and the last lane, and two sites exchanged. Then a missing word. -/
theorem sharp : ∀ j ∈ edges, rowOk (after j id) j = true ∧
    (∀ a ∈ [0,41,79], rowOk (after j (· + unitAt a 0)) j = false ∧ rowOk (after j (· - unitAt a 104)) j = false) ∧
    rowOk (after j (trade 0 79)) j = false ∧
    rowOk (lanesOf (fun i ↦ bif Nat.beq i j then none else bills.find i) fees.find seedWord) j = false ∧
    rowOk (lanesOf bills.find (fun q ↦ bif Nat.beq q (cell j).source then none else fees.find q) seedWord) j = false := by
  have all : ∀ j ∈ edges, Sharp j := by
    unfold edges
    exact List.forall_mem_cons.mpr ⟨sharp0,List.forall_mem_cons.mpr ⟨sharp511,List.forall_mem_cons.mpr ⟨sharp512,
      List.forall_mem_cons.mpr ⟨sharp2047,List.forall_mem_cons.mpr ⟨sharp2048,List.forall_mem_cons.mpr ⟨sharp4095,
      List.forall_mem_cons.mpr ⟨sharp4096,List.forall_mem_cons.mpr ⟨sharp30000,List.forall_mem_cons.mpr ⟨sharp57343,
      List.forall_mem_cons.mpr ⟨sharp57344,List.forall_mem_cons.mpr ⟨sharp59392,List.forall_mem_cons.mpr ⟨sharp59648,
      List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact all

/-- The word of the next label in the place of this one. -/
theorem next_word : ∀ j ∈ edges, rowOk (after j fun _ ↦ (bills.find ((j+1)%59649)).getD 0) j = false := by
  decide +kernel

/-- A longer range is refused: at 59,649 it asks for a word that is not there. Nothing is evaluated. -/
theorem longer_refused : bills.holds billWord 0 59650 = false := by
  refine Bool.eq_false_iff.mpr fun long ↦ ?_
  obtain ⟨w,there,_⟩ := Bank.holds_get long (i := 59649) (by omega) (by omega)
  exact Option.some_ne_none w (there.symm.trans (Bank.holds_none bills_ok (i := 59649) (.inr (by omega))))

/-- A shifted range is refused: at 0 it leaves out a word that is there. -/
theorem shifted_refused : bills.holds billWord 1 59649 = false := by
  refine Bool.eq_false_iff.mpr fun late ↦ ?_
  obtain ⟨w,there,_⟩ := Bank.holds_get bills_ok (i := 0) (by omega) (by omega)
  exact Option.some_ne_none w (there.symm.trans (Bank.holds_none late (i := 0) (.inl (by omega))))

theorem last_row : rows 59649 = none ∧ (rows 59648).isSome = true ∧ (bills.find 59648).isSome = true ∧
    bills.find 59649 = none ∧ rowBank.find 117 = none ∧ pageBank.find 467 = none ∧
    lanesOk lanes rows 2 59648 = false ∧ namesOk index cell rows 2 59648 = false := by decide +kernel

/-- The rows end with the last label, and so do the words. -/
theorem ends_there : rows 59649 = none ∧ (rows 59648).isSome = true ∧ (bills.find 59648).isSome = true ∧
    bills.find 59649 = none ∧ rowBank.find 117 = none ∧ pageBank.find 467 = none ∧
    lanesOk lanes rows 2 59648 = false ∧ namesOk index cell rows 2 59648 = false ∧
    bills.holds billWord 0 59650 = false ∧ bills.holds billWord 1 59649 = false := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := last_row
  exact ⟨a,b,c,d,e,f,g,h,longer_refused,shifted_refused⟩

/-- A row whose cuts are those of the next row, and a row without its last cut. -/
theorem wrong_cuts : ∀ j ∈ [1,512,4096,30000,59646],
    namesOk index cell (fun i ↦ (rows i).map fun r ↦ { r with cuts := (rows (i+1)).elim [] BillRow.cuts }) 1 j = false ∧
    namesOk index cell (fun i ↦ (rows i).map fun r ↦ { r with cuts := r.cuts.dropLast }) 1 j = false ∧
    lanesOk lanes (fun i ↦ (rows i).map fun r ↦ { r with cuts := r.cuts.dropLast }) 1 j = false := by decide +kernel

end
end Domino.Motif.Bind.BillTest.Store
