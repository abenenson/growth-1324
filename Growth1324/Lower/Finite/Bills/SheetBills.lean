module

public import Growth1324.Lower.Finite.Bills.BillTest
public import Growth1324.Lower.Check.AssembledRecord

/-! # The bills of a sheet of copies

`sheet_law` ends in the premise `bills` of `finite80_of_parts`, for one site and word for word. Its list is
`picksOf s`, its budgets are `budgetOf s seed`, and the discount of a copy is read through its source.

The sheet and the price menu are lists, and `s.rows[i]` walks to its entry. The tests here read both through
functions of the place. `Reads` proves such a function right, by one pass over the list or without any pass
when the list is written by a rule. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.Assembly
open Finset Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump Rule BillTest
noncomputable section

section Sheet
variable {ps : List (Code × Mark)} {S lo hi : ℕ} (s : Copy.Sheet S lo hi (sourceCodes ps))
variable (seed : Fin (sourceCodes ps).length)

/-- The place of a copy's source in the price menu. -/
def placeOf (c : Option (Fin s.rows.length)) : ℕ := (home (sourceOf s seed c)).val

theorem picksOf_get (j : ℕ) (h : j < s.rows.length) :
    (picksOf s)[j]? = some (s.rows[j].label,some ⟨j,h⟩) := by
  rw [picksOf,List.getElem?_map,List.getElem?_eq_getElem (by simpa using h)]
  simp

theorem picksOf_length : (picksOf s).length = s.rows.length := by simp [picksOf]

/-- The accepted table of row numbers, for the list of copies. -/
theorem sheet_places {t : PickTable ℕ} (found : t.pickOk (numbered s) = true) : Places t (picksOf s) := by
  refine places_of (fun j ↦ ?_) found
  rw [numbered,picksOf,List.getElem?_map,List.getElem?_map,Option.map_map]
  cases e : (List.finRange s.rows.length)[j]? with
  | none => rfl
  | some i =>
    obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp e
    simp

/-- Label, budget and source of row `j`, from fast readers of the sheet and of the source budgets. -/
def pickAt (line : ℕ → Option Copy.Line) (money : ℕ → Option ℕ) (S j : ℕ) : Option (Code × ℤ × ℕ) :=
  match line j with
  | some e =>
    match money e.source with
    | some b => some (e.label,((b*e.tick/S : ℕ) : ℤ),e.source)
    | none => none
  | none => none

variable {line : ℕ → Option Copy.Line} {money : ℕ → Option ℕ}

theorem pickAt_reads (lines : Reads line 0 s.rows) (budgets : Reads money 0 (ps.map fun x ↦ x.2.budget))
    (j : ℕ) (x : Code × Option (Fin s.rows.length)) (hx : (picksOf s)[j]? = some x) :
    pickAt line money S j = some (x.1,budgetOf s seed x.2,placeOf s seed x.2) := by
  have h : j < s.rows.length := by
    have := (List.getElem?_eq_some_iff.mp hx).1
    rwa [picksOf_length] at this
  rw [picksOf_get s j h,Option.some.injEq] at hx
  subst hx
  have row := lines.get ⟨j,h⟩
  have lt : s.rows[j].source < ps.length := (home (sourceOf s seed (some ⟨j,h⟩))).isLt
  have b := budgets.get ⟨s.rows[j].source,by simpa using lt⟩
  simp only [List.get_eq_getElem,List.getElem_map] at row b
  simp only [pickAt,row,b]
  rfl

variable {t : PickTable ℕ} {T : RunTable} {rows : ℕ → Option BillRow} {a n m : ℕ}

/-- **The shared test** of the rows `a, …, a+n-1`, once for all sites. -/
theorem sheet_cuts (found : t.pickOk (numbered s) = true) (lines : Reads line 0 s.rows)
    (budgets : Reads money 0 (ps.map fun x ↦ x.2.budget))
    (ok : cutsOk t T (pickAt line money S) rows n a = true) :
    CutRange t (picksOf s) T (budgetOf s seed) (placeOf s seed) rows a n :=
  cutsOk_sound (sheet_places s found) (pickAt_reads s seed lines budgets) ok

/-- Every sheet row present at an index in `[a, a+n)` pays at site `D`. -/
abbrev SheetRange (T : RunTable) (D : SiteData ps.length) (a n : ℕ) : Prop :=
  BillRange (picksOf s) (budgetOf s seed) (fun c ↦ D.discount (home (sourceOf s seed c))) T D.bills a n

/-- What a site must share with its columns: the bills, and the discounts that the columns have. -/
structure Holds (t : PickTable ℕ) (cols : BillColumns) (D : SiteData ps.length) : Prop where
  bills : cols.Fits t D.bills
  discount : ∀ i v, cols.discount i.val = some v → D.discount i = v

/-- A site that takes its bills and discounts from the columns. -/
def fill {n : ℕ} (D : SiteData n) (t : PickTable ℕ) (cols : BillColumns) : SiteData n :=
  { D with bills := cols.table t, discount := fun i ↦ (cols.discount i.val).getD 0 }

theorem fill_holds (D : SiteData ps.length) (t : PickTable ℕ) (cols : BillColumns) :
    Holds t cols (fill D t cols) where
  bills := cols.table_fits t
  discount i v h := by
    change (cols.discount i.val).getD 0 = v
    rw [h,Option.getD_some]

variable {cols : BillColumns} {D : SiteData ps.length}

/-- **One page of one site.** -/
theorem sheet_range (found : t.pickOk (numbered s) = true)
    (cuts : CutRange t (picksOf s) T (budgetOf s seed) (placeOf s seed) rows a n) (holds : Holds t cols D)
    (ok : billsOk cols rows n a = true) : SheetRange s seed T D a n :=
  .of_tests (sheet_places s found) cuts holds.bills (fun _ _ h ↦ holds.discount _ _ h) ok

/-- **The premise `bills` of `finite80_of_parts`** at one site. -/
theorem sheet_law (holds : Holds t cols D)
    (start : startOk cols D.chain (budgetOf s seed none) (T.keep []) (placeOf s seed none) = true)
    (all : SheetRange s seed T D 0 n) (size : s.rows.length ≤ n) :
    BillLaw (picksOf s) none (budgetOf s seed) (fun c ↦ D.discount (home (sourceOf s seed c))) T D.chain
      D.bills :=
  bill_law holds.bills (fun _ _ h ↦ holds.discount _ _ h) start all ((picksOf_length s).trans_le size)

/-- The premise as it stands in `finite80_of_parts`, for all eighty sites. -/
theorem sheet_laws {D : Fin 80 → SiteData ps.length} {cols : Fin 80 → BillColumns}
    (holds : ∀ a, Holds t (cols a) (D a))
    (start : ∀ a, startOk (cols a) (D a).chain (budgetOf s seed none) (T.keep []) (placeOf s seed none) = true)
    (all : ∀ a, SheetRange s seed T (D a) 0 n) (size : s.rows.length ≤ n) :
    ∀ a, BillLaw (picksOf s) none (budgetOf s seed) (fun t ↦ (D a).discount (home (sourceOf s seed t)))
      T (D a).chain (D a).bills :=
  fun a ↦ sheet_law s seed (holds a) (start a) (all a) size

end Sheet

end
end Domino.Motif.Bind.Assembly
