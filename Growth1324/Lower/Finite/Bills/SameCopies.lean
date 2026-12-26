module

public import Growth1324.Lower.Finite.Bills.PaidLabels

/-! # The bills on another table of the same copies

`Finite/Copies/Stored/AllCopies.lean` constructs the full sheet from its own table. If the two tables agree on the
59,649 rows, their sheets agree. With the site and run hypotheses, `bills_of` transfers the bill law. `agree_of` checks equality in
one pass over the numbers. It does not ask how the other table is built. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.BillTest.Store
open Checker Checker.Direct Checker.Direct.Cuts Rule PackedSite SiteWords SiteWords.Real
open Assembly (sourceCodes home picksOf budgetOf sourceOf placeOf SiteData Holds fill fill_holds)
open Ticks.Real (ps frame law seed)
open _root_.Domino.Motif.Bind.BillTest.Real (seedWord chainAt)

/-! ## One pass over two tables -/

def cellSame (c d : Ticks.Cell) : Bool :=
  Nat.beq c.key d.key && (Nat.beq c.source d.source && (Nat.beq c.cut d.cut &&
    (Nat.beq c.tick d.tick && Nat.beq c.budget d.budget)))

theorem cellSame_eq {c d : Ticks.Cell} (h : cellSame c d = true) : c = d := by
  simp only [cellSame,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨k,s,u,f,b⟩ := h
  cases c
  cases d
  simp only at k s u f b
  subst k s u f b
  rfl

/-- The rows `i, …, i+2^d-1` agree, as far as they are below `n`. -/
def agreeOk (c d : ℕ → Ticks.Cell) (n : ℕ) : ℕ → ℕ → Bool
  | 0, i => Nat.ble n i || cellSame (c i) (d i)
  | k+1, i => agreeOk c d n k i && agreeOk c d n k (i+2^k)

theorem agree_of {c d : ℕ → Ticks.Cell} {n k : ℕ} (h : agreeOk c d n k 0 = true) (size : n ≤ 2^k) :
    ∀ i < n, c i = d i := by
  have go : ∀ (k i : ℕ), agreeOk c d n k i = true → ∀ j, i ≤ j → j < i+2^k → j < n → c j = d j := by
    intro k
    induction k with
    | zero =>
      intro i h j lo hi lt
      obtain rfl : j = i := by omega
      rw [agreeOk,Bool.or_eq_true,Nat.ble_eq] at h
      exact cellSame_eq (h.resolve_left (by omega))
    | succ k ih =>
      intro i h j lo hi lt
      rw [agreeOk,Bool.and_eq_true] at h
      rw [pow_succ] at hi
      by_cases l : j < i+2^k
      · exact ih i h.1 j lo l lt
      · exact ih (i+2^k) h.2 j (by omega) (by omega) lt
  exact fun i hi ↦ go k 0 h i (Nat.zero_le i) (by omega) hi

/-! ## Equal sheets -/

theorem sheet_ext {S lo hi : ℕ} {codes : List Code} {s t : Copy.Sheet S lo hi codes} (h : s.rows = t.rows) : s = t := by
  cases s
  cases t
  cases h
  rfl

/-- Two tables with the same rows give the same sheet. The number of rows stays a variable here, so that nothing
unfolds the list. -/
theorem sheet_congr {ps : List (Code × Mark)} {S lo hi n u v : ℕ} {F : Ticks.Frame} {c d : ℕ → Ticks.Cell}
    (law : F.Law ps) (h : Ticks.RangeLaw S lo hi F c 0 n u v) (h' : Ticks.RangeLaw S lo hi F d 0 n u v)
    (same : ∀ i < n, c i = d i) : Ticks.sheetOf law h = Ticks.sheetOf law h' :=
  sheet_ext (List.map_congr_left fun i hi ↦ by rw [Nat.zero_add,same i (List.mem_range.mp hi)])

variable {u v : ℕ} {other : ℕ → Ticks.Cell}
  (h : Ticks.RangeLaw (10^16) 11125177934813463 11267831542479283 frame other 0 59649 u v)
  (same : ∀ i < 59649, other i = cell i)
-- Agreement on all 59,649 rows transfers the copy law to the bill store.
include h same in
theorem copy_law : CopyLaw u v :=
  h.congr (b := 0) fun i hi ↦ by rw [Nat.zero_add]; exact (same i hi).symm
/-- The other table and the bill store give equal sheets when their 59,649 rows agree. -/
theorem sheet_same : Ticks.sheetOf law h = Ticks.sheetOf law (copy_law h same) :=
  sheet_congr law h (copy_law h same) same

include same in
/-- **The premise `bills` of `finite80_of_parts`** for the sheet of the other table. -/
theorem bills_of {D : Fin 80 → SiteData ps.length} (holds : ∀ a, Holds index (lanes.site a) (D a))
    (first : ∀ a, (D a).chain.a = chainAt a.val) (second : ∀ a, (D a).chain.b = 11125177934813463)
    {T : RunTable} (agrees : Agrees T cell rows 59649) (root : T.keep [] = 1125177934813463)
    (nn : ∀ x ∈ picksOf (Ticks.sheetOf law h), 0 ≤ T.keep x.1) :
    ∀ a, BillLaw (picksOf (Ticks.sheetOf law h)) none (budgetOf (Ticks.sheetOf law h) seed)
      (fun t ↦ (D a).discount (home (sourceOf (Ticks.sheetOf law h) seed t))) T (D a).chain (D a).bills := by
  revert nn
  rw [sheet_same h same]
  exact fun nn ↦ bills_law (copy_law h same) holds first second agrees root nn

end Domino.Motif.Bind.BillTest.Store
