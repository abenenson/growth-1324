module

public import Growth1324.Lower.Finite.Sites.Walks.SiteData
public import Growth1324.Lower.Check.FiniteRecord

/-! # The tests in the form of the Lower top module

`LowerTop.bound_of_inputs` asks each site for its columns and for `SiteTests`. Both are given here for all eighty sites.
The records are the same as those of `Growth1324.Lower.Finite.Sites.Walks.SiteData`. What is left to show is that the
table of kept sums has the shared number `keep` at each label. `AllSites.lean` supplies this for the stored table. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open Domino.Motif.Bind.Rule.Real

/-- The columns of site `a`. -/
noncomputable def columns (a : Fin 80) : LowerTop.Columns where
  z d := (lane 192 (z d) a.val : ℕ)
  exact := (record a).exact
  masked := (record a).masked
  kept := (record a).kept
  exact_ok := (record a).exact_ok
  masked_ok := (record a).masked_ok
  kept_ok := (record a).kept_ok

theorem recordOf_columns (a : Fin 80) : LowerTop.recordOf a (columns a) = record a := rfl

/-- **The premise `tests` of `LowerTop.bound_of_inputs`** at the columns of all eighty sites, from the tests by places. -/
theorem site_tests (R : LowerTop.RunSupply) (kept : ∀ i < 60000, (keep i : ℤ) = R.keep (widths (label i)))
    (a : Fin 80) : LowerTop.SiteTests (LowerTop.runs R.keep) (LowerTop.recordOf a (columns a)) :=
  LowerTop.tests_of_places (LowerTop.recordOf_reads a (columns a)) R (record_start a) (record_floors a) kept
    (own := ownAt a.val) (fun _ hi _ hj e ↦ (own_row hi hj e).imp fun _ h ↦ ⟨h.1,h.2 a.val a.2⟩)
    (fun _ hi no ↦ own_none hi no a.2) cutAt
    (entry := fun mode c ↦ Lanes.site a.val (entry (read sites) mode c)) (fun mode ↦ (record_parts a mode).1)
    fun mode ↦ (record_parts a mode).2

end Domino.Motif.Bind.Rule.Lanes.Data
