module

public import Growth1324.Lower.Check.FiniteRecord

/-! # What the top refuses

**Crossed site tables.** Each of the five stored tables of a site tells all eighty sites apart, with the real numbers.
So a record reads the tables of one site only (`one_site`), and one table taken from another site is enough for a
refusal. `recordOf_reads` is the accepted twin of each of them.

The columns that only one site has are not told apart by `Reads`. They are a site's own numbers, and only its tests speak
of them.

**Rows.** A changed row key, a changed word, a missing word and an incomplete code are refused. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.LowerTop.Test
open Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Assembly (Holds)
open Rule.Real (place)
open Ticks.Real (ps)
open Ticks.Full (table table_law)
open BillTest.Real (chainAt)
open SourceMarks (Draws)
open SourceMarks.Full (point expo)
open SiteWords.Real (fees fee fee_present)
open PackedSite (Form)
open SiteWords (low)

/-! ## The stored numbers of all sites -/

theorem chains_apart : ∀ a b : Fin 80, chainAt a.val = chainAt b.val → a = b := by decide +kernel

/-- Entries 2396, 1285, 179 and 2399 together distinguish the eighty sites. -/
noncomputable def pointKey (a : Fin 80) : List ℤ :=
  [SourceMarks.entry (point a) 2396,SourceMarks.entry (point a) 1285,SourceMarks.entry (point a) 179,
    SourceMarks.entry (point a) 2399]

theorem points_apart : ∀ a b : Fin 80, pointKey a = pointKey b → a = b := by decide +kernel

theorem expos_apart : ∀ a b : Fin 80, SourceMarks.entry (expo a) 0 = SourceMarks.entry (expo b) 0 → a = b := by
  decide +kernel

theorem fees_apart : ∀ a b : Fin 80, fee a 0 = fee b 0 → a = b := by decide +kernel

/-- The word of the bills of the first row. -/
noncomputable def firstBill : ℕ := (BillTest.Store.bills.find 0).getD 0

theorem bills_apart : ∀ a b : Fin 80, SiteWords.lower a.val firstBill = SiteWords.lower b.val firstBill → a = b := by
  decide +kernel

/-! ## One table fixes the site -/

variable {a b : Fin 80} {D : Record}

theorem site_of_points {D : Assembly.SiteData ps.length} (h : ∀ i, D.point i = SourceMarks.entry (point a) i.val)
    (u : ∀ i, D.point i = SourceMarks.entry (point b) i.val) : a = b := by
  have same (i : ℕ) (hi : i < 2400) : SourceMarks.entry (point a) i = SourceMarks.entry (point b) i :=
    (h ⟨i,hi.trans_eq SourceLink.ps_length.symm⟩).symm.trans (u ⟨i,hi.trans_eq SourceLink.ps_length.symm⟩)
  refine points_apart a b ?_
  rw [pointKey,pointKey,same 2396 (by decide),same 1285 (by decide),same 179 (by decide),same 2399 (by decide)]

theorem site_of_expos {D : Assembly.SiteData ps.length} (h : ∀ i, D.expo i = SourceMarks.entry (expo a) i.val)
    (u : ∀ i, D.expo i = SourceMarks.entry (expo b) i.val) : a = b :=
  have first : 0 < ps.length := by rw [SourceLink.ps_length]; decide
  expos_apart a b ((h ⟨0,first⟩).symm.trans (u ⟨0,first⟩))

theorem site_of_fees {D : Assembly.SiteData ps.length} {k k' V V' E E' : ℕ}
    (h : Draws D k a fees.get V E) (u : Draws D k' b fees.get V' E') : a = b := by
  have first : 0 < ps.length := by rw [SourceLink.ps_length]; decide
  obtain ⟨z,hz,_⟩ := fee_present (q := 0) (by decide)
  have x := h.discount ⟨0,first⟩ _ (by rw [hz,Option.map_some])
  have y := u.discount ⟨0,first⟩ _ (by rw [hz,Option.map_some])
  refine fees_apart a b ?_
  rw [fee,fee,hz,Option.map_some,Option.map_some]
  exact x.symm.trans y

theorem site_of_bills {D E : Assembly.SiteData ps.length}
    (h : Holds BillTest.Store.index (BillTest.Store.lanes.site a) D)
    (u : Holds BillTest.Store.index (BillTest.Store.lanes.site b) E) (same : D.bills = E.bills) : a = b := by
  have law := BillTest.Store.copy_law table_law Rule.Real.same_cell
  obtain ⟨z,hz,x,_⟩ := BillTest.Store.walk_reads law h (j := 0) (by decide)
  obtain ⟨w,hw,y,_⟩ := BillTest.Store.walk_reads law u (j := 0) (by decide)
  obtain rfl := Option.some.inj (hz.symm.trans hw)
  rw [same] at x
  refine bills_apart a b ?_
  rw [firstBill,hz]
  exact Int.ofNat.inj (x.symm.trans y)

/-- **A record reads the tables of one site only.** -/
theorem one_site (h : Reads a D) (u : Reads b D) : a = b :=
  chains_apart a b (h.first.symm.trans u.first)

/-! ## One crossed table is refused -/

section Crossed
variable (c : Columns)

/-- Nothing is crossed. -/
example : Reads a (recordOf a c) := recordOf_reads a c

theorem crossed_record (ne : a ≠ b) : ¬ Reads a (recordOf b c) := fun h ↦ ne (one_site h (recordOf_reads b c))

theorem crossed_chain (ne : a ≠ b) : ¬ Reads a { recordOf a c with chain := (recordOf b c).chain } :=
  fun h ↦ ne (chains_apart a b h.first.symm)

theorem crossed_points (ne : a ≠ b) : ¬ Reads a { recordOf a c with point := (recordOf b c).point } := fun h ↦
  ne (site_of_points h.sources.point fun _ ↦ rfl)

theorem crossed_expos (ne : a ≠ b) : ¬ Reads a { recordOf a c with expo := (recordOf b c).expo } := fun h ↦
  ne (site_of_expos h.sources.expo fun _ ↦ rfl)

theorem crossed_discounts (ne : a ≠ b) : ¬ Reads a { recordOf a c with discount := (recordOf b c).discount } := fun h ↦
  ne (site_of_fees h.sources ⟨h.sources.power,h.sources.point,h.sources.expo,(recordOf_reads b c).sources.discount⟩)

theorem crossed_bills (ne : a ≠ b) : ¬ Reads a { recordOf a c with bills := (recordOf b c).bills } := fun h ↦
  ne (site_of_bills h.bills (recordOf_reads b c).bills rfl)

/-- A whole family that is moved by one site is refused, already at the first site. -/
theorem moved_refused (c : Fin 80 → Columns) : ¬ ∀ a, Reads a (recordOf (a+1) (c (a+1))) := fun h ↦
  crossed_record (c (0+1)) (by decide : (0 : Fin 80) ≠ 0+1) (h 0)

/-- The two sites next to the ends, which the real records begin with. -/
example : ¬ Reads 1 (recordOf 79 c) ∧ ¬ Reads 79 (recordOf 1 c) ∧ Reads 1 (recordOf 1 c) ∧ Reads 79 (recordOf 79 c) :=
  ⟨crossed_record c (by decide),crossed_record c (by decide),recordOf_reads 1 c,recordOf_reads 79 c⟩

end Crossed

/-! ## Columns and kept sums that are there -/

/-- `w` words that are all one. -/
def ones (w : ℕ) : ℕ := (2^(64*w)-1)/(2^64-1)

/-- A column of `n` words that are all one. -/
def filled (n : ℕ) : Rule.Book := (List.range ((n+2047)/2048)).map fun c ↦
  (List.range ((min (n-2048*c) 2048+63)/64)).map fun p ↦ ones (min (min (n-2048*c) 2048-64*p) 64)

/-- Columns of the right lengths exist, so the statements above are not empty. -/
def someColumns : Columns where
  z _ := 0
  exact := filled Rule.Real.index.size
  masked := filled Rule.Real.index.size
  kept := filled (5*14743)
  exact_ok := by decide +kernel
  masked_ok := by decide +kernel
  kept_ok := by decide +kernel

/-- One word less is refused. -/
theorem short_refused : (filled (5*14743-1)).ok (5*14743) = false := by decide +kernel

example : Reads 5 (recordOf 5 someColumns) ∧ ¬ Reads 5 (recordOf 6 someColumns) :=
  ⟨recordOf_reads 5 _,crossed_record _ (by decide)⟩

/-- A kept sum that is not there reads as zero. No supply of runs has one. -/
theorem missing_kept_refused (R : RunSupply) {i : ℕ} (hi : i < 60000) :
    R.keep (Rule.widths (Rule.Real.label i)) ≠ 0 := (R.stored i (Nat.zero_le i) hi).ne'

/-! ## Rows, words and codes -/

/-- The key of row 5 raised by one. The walk over the places passes five rows and no more. `take0` is the accepted
twin. -/
theorem changed_key_refused : Rule.Real.takeRows Rule.Real.nameAt
    (fun j ↦ Rule.Real.rowKey j+bif Nat.beq j 5 then 1 else 0) 4096 0 0 = 5 := by decide +kernel

/-- One word raised by one unit, all word reads shifted by one, and 60000 rows requested instead of 59649. `same_words` is the
accepted twin. -/
theorem changed_words_refused :
    table.words (fun k ↦ BillTest.Store.rowWord k+bif Nat.beq k 116 then 1 else 0) 512 0 59649 = false ∧
    table.words (fun k ↦ BillTest.Store.rowWord (k+1)) 512 0 59649 = false ∧
    table.words BillTest.Store.rowWord 512 0 60000 = false := by decide +kernel

/-- A code that does not end with its length. `whole` is the accepted twin. -/
theorem incomplete_refused : Checker.Direct.Chart.wholeOk (ps++[([1,1],⟨1,0,0⟩)]) = false := by decide +kernel

/-- The empty label is not a row, so it is not paid. Its key is below the key of the first row. -/
theorem empty_unpaid : Ticks.Full.picks.paid (Rule.widths (Rule.Real.label 0)) = false :=
  Rule.Real.unpaid (by decide) fun j hj ↦ ne_of_gt
    ((show Rule.Real.key 0 < Ticks.Full.first Ticks.Full.word0 by decide +kernel).trans_le
      (table_law.low j (Nat.zero_le j) (by omega)))

/-- The label of the first row is paid. It is the accepted twin. -/
theorem first_paid : ∃ i < 60000, Ticks.Full.picks.paid (Rule.widths (Rule.Real.label i)) = true := by
  obtain ⟨i,hi,e⟩ := Rule.Real.row_place (j := 0) (by decide)
  exact ⟨i,hi,(Rule.Real.paid_row hi (by decide) e).2⟩

end Domino.Motif.Bind.LowerTop.Test
