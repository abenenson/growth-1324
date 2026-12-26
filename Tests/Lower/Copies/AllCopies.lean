module

public import Growth1324.Lower.Finite.Copies.Stored.AllCopies

/-! # Refused changes of the full sheet

`Tests.Lower.Copies.StoredCopies` has the refusals of single rows on one page. Here are those that belong to the whole: a
bad row anywhere stops its word and every rope that holds it, words in a wrong order do not join, the last word ends
after 257 rows. Six unpaid labels are checked. Seven changes cover all 117 words, and shortening skips empty lists. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full
open Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Copy
open Assembly (sourceCodes budgetOf)
open Ticks.Real (frame ps bank restWord seed)

local notation "tens" => (10^16 : ℕ)
local notation "low" => (11125177934813463 : ℕ)
local notation "high" => (11267831542479283 : ℕ)

/-! ## A bad row stops everything above it -/

section Any
variable {S lo hi : ℕ} {F : Frame} {w v n i u j k : ℕ}

theorem word_refused (l : i ≤ j) (r : j < i+n) (bad : cellOk S lo hi F (cellAt w j) = false) :
    pageOk S lo hi F w v n i u = false := Bool.eq_false_iff.mpr fun h ↦
  absurd (bad.symm.trans ((RangeLaw.of_page h).ok j l r)) Bool.false_ne_true

theorem order_refused (l : i ≤ j) (jk : j < k) (r : k < i+n) (bad : (cellAt w k).key ≤ (cellAt w j).key) :
    pageOk S lo hi F w v n i u = false := Bool.eq_false_iff.mpr fun h ↦
  absurd ((RangeLaw.of_page h).up j k l jk r) (Nat.not_lt.mpr bad)

theorem rope_refused {t : Rope} (r : j < n) (bad : cellOk S lo hi F (t.cell j) = false) :
    ¬RangeLaw S lo hi F t.cell 0 n u v := fun h ↦
  absurd (bad.symm.trans (h.ok j (Nat.zero_le _) (by omega))) Bool.false_ne_true

/-- A row that passes has one mask only. -/
theorem mask_refused {codes : List Code} {e : Line} {l : List ℕ} (h : e.Good S lo hi codes) (ne : l ≠ e.kept) :
    ¬Line.Good S lo hi codes { e with kept := l } := fun g ↦ ne (g.2.2.1.symm.trans h.2.2.1)

end Any

/-- **No row passes with a mask that leaves out gap 0.** -/
theorem gap_zero_refused : ∀ e ∈ sheet.rows,
    ¬Line.Good tens low high (sourceCodes ps) { e with kept := e.kept.erase 0 } := fun e he ↦
  mask_refused (sheet.good e he) fun h ↦ by
    have a := congrArg List.length h
    rw [List.length_erase_of_mem (gap_zero e he)] at a
    have b := List.length_pos_of_mem (gap_zero e he)
    omega

/-! ## One row of each word -/

noncomputable def passes (c : Cell) : Bool := cellOk tens low high frame c

/-- A row of word `k`, at a place that moves with `k`. -/
noncomputable def pick (k : ℕ) : Cell := table.cell (512*k+37*k%257)

noncomputable def refusedBy (f : Cell → Cell) : Bool :=
  (List.range 117).all fun k ↦ passes (pick k) && !passes (f (pick k))

theorem tick_refused : refusedBy (fun c ↦ { c with tick := c.tick+1 }) = true := by decide +kernel
theorem budget_refused : refusedBy (fun c ↦ { c with budget := c.budget+1 }) = true := by decide +kernel
theorem after_refused : refusedBy (fun c ↦ { c with source := c.source+1 }) = true := by decide +kernel
theorem before_refused : refusedBy (fun c ↦ { c with source := c.source-1 }) = true := by decide +kernel
theorem empty_refused : refusedBy (fun c ↦ { c with source := 0 }) = true := by decide +kernel

/-- An index past the sources or past the cut lists reads no record. -/
theorem absent_refused : refusedBy (fun c ↦ { c with source := 2400 }) = true ∧
    refusedBy (fun c ↦ { c with cut := 281 }) = true := by decide +kernel

/-- Drop the last deletion in both numberings. The refusal test skips an empty first list. -/
noncomputable def shorter : Frame :=
  { frame with cuts := fun i ↦ (bank.get i).map fun a ↦ (a.1.dropLast,a.2.dropLast) }

theorem shorter_refused : (List.range 117).all (fun k ↦ ((bank.get (pick k).cut).any fun a ↦ a.1.isEmpty) ||
    !cellOk tens low high shorter (pick k)) = true := by decide +kernel

/-! ## Order and end of the words -/

/-- Neighbours fit only in order. Words 0 through 115 also fail the comparison with themselves. -/
theorem swap_refused : (List.range 116).all (fun k ↦
    let a := (table.cell (512*k)).key
    let b := (table.cell (512*k+511)).key+1
    let c := (table.cell (512*k+512)).key
    let d := (table.cell (min (512*k+1023) 59648)).key+1
    Nat.ble b c && (!Nat.ble d a && !Nat.ble b a)) = true := by decide +kernel

/-- The last word has 257 rows and nothing after them. With one row more it fails, whatever the bounds. -/
theorem tail_exact : passes (cellAt word116 256) = true ∧ passes (cellAt word116 257) = false ∧
    word116 >>> (256*257) = 0 ∧ table.exact 59648 = false ∧ table.exact 59650 = false := by decide +kernel

theorem tail_refused (u v : ℕ) : pageOk tens low high frame word116 v 258 0 u = false :=
  word_refused (Nat.zero_le _) (by decide) tail_exact.2.1

/-! ## What the pick table finds -/

/-- Rows at both ends of words, of modules and of the table are found at their places. -/
theorem place_found : ∀ i ∈ [0,511,512,2047,2048,32767,32768,59391,59392,59648],
    picks.find (table.cell i).label = some i := by decide +kernel

/-- Both skipped labels, three labels without a source and the empty label are not paid. -/
theorem unpaid : ∀ i ∈ [0,1,2,3,4,5], picks.paid (cellAt restWord i).label = false := by decide +kernel

/-! ## The seed -/

theorem old_seed_refused : seedOk tens frame { cellAt restWord 0 with budget := 2891032493643304 } = false ∧
    budgetOf sheet seed none ≠ 2891032493643304 :=
  ⟨by decide +kernel,by rw [seed_facts.2.2]; decide⟩

end Domino.Motif.Bind.Ticks.Full
