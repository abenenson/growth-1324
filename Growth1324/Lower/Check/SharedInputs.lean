module

public import Growth1324.Lower.Check.RowsAtPlaces
public import Growth1324.Lower.Check.MenuRecord

/-! # The open inputs that all eighty sites share

These are statements, and nothing here supplies them. The fixed data include the 2,400
sources `Ticks.Real.ps`, the sheet `Ticks.Full.sheet`, the menu, and the cuts of the bill store.

* `PaidRows`: the price rows of all sources.
* `RunSupply`: the boxes of the runs, the ends of the stored cuts, and the kept sums, for the run table `runs keep`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.LowerTop
open Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Checker.Direct.Chart (RowsPaid)
open Assembly
open Rule (widths)
open Rule.Real (menu label Places listed)
open Ticks.Real (ps)
open Ticks.Full (sheet)
noncomputable section

/-- **What the price rows must supply**: the premise `paid` of `finite80_of_parts` for all 2,400 sources. -/
abbrev PaidRows : Prop :=
  RowsPaid ps (1000000/11000001) (11000001/1000000-joint (1000000/11000001) [] []) 0 2400

/-- The run table that the bills read: the ends of the stored cuts, and the kept sums of another table. -/
def runs (keep : Code → ℤ) : RunTable := BillTest.runsOf BillTest.Store.index BillTest.Store.rows keep

/-- **What the tables of runs and of kept sums must supply.** -/
structure RunSupply where
  params : Params
  grid : params.g = Join.grid
  depth : ℕ
  box : rootOK params depth = true
  shelf : Shelf
  boxes : shelf.ok params = true
  keep : Code → ℤ
  /-- Each stored cut contains the box of its run. -/
  paths : PathLaw shelf.read (picksOf sheet) (runs keep)
  /-- The kept sums are lower bounds, at every code. -/
  low : ∀ p, tick (keep p) ≤ coefficient Join.grid root8 p
  /-- The kept value is strictly positive at every menu place, excluding zero even when nonnegativity suffices. -/
  stored : Places (fun i ↦ 0 < keep (widths (label i))) 0 60000
  /-- The number at the empty code that the start test of the bills has read. -/
  root : keep [] = 1125177934813463

/-- The premise `keep_nn`. -/
theorem RunSupply.nn (R : RunSupply) : ∀ f ∈ menu.labels, 0 ≤ (runs R.keep).keep (widths f) :=
  Rule.Real.forall_places.mpr fun i l r ↦ (R.stored i l r).le

/-- Each pick has the label of a row. This is for any sheet, so that nothing unfolds the real list. -/
private theorem picks_label {S lo hi : ℕ} {l : List (Code × _)} (s : Copy.Sheet S lo hi (sourceCodes l))
    {x : Code × Option (Fin s.rows.length)} (hx : x ∈ picksOf s) : ∃ e ∈ s.rows, e.label = x.1 := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨_,List.getElem_mem j.2,rfl⟩

/-- The kept sums of the paid labels are among those of the menu. -/
theorem RunSupply.picked (R : RunSupply) : ∀ x ∈ picksOf sheet, 0 ≤ (runs R.keep).keep x.1 := by
  intro x hx
  obtain ⟨e,he,l⟩ := picks_label sheet hx
  obtain ⟨i,hi,same⟩ := listed e he
  have w : widths (label i) = x.1 := same.trans l
  change 0 ≤ R.keep x.1
  rw [← w]
  exact (R.stored i (Nat.zero_le i) hi).le

end
end Domino.Motif.Bind.LowerTop
