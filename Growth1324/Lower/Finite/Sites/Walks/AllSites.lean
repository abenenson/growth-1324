module

public import Growth1324.Lower.Finite.Sites.Walks.SiteInputs
public import Growth1324.Lower.Finite.Sites.KeptSums.SameTable

/-! # The tests of all sites for the one table of kept sums

With `keep_same` nothing is left to show about the kept sums: any `RunSupply` that reads them from the table of
`KeepStore` has the tests of all eighty sites. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.Rule.Lanes.Data

/-- **All tests of all eighty sites**, for each supply of runs whose kept sums are those of the stored table. -/
theorem tests_of_supply (R : LowerTop.RunSupply) (same : R.keep = keepZ KeepStore.kept.rack.read) (a : Fin 80) :
    LowerTop.SiteTests (LowerTop.runs R.keep) (LowerTop.recordOf a (columns a)) :=
  site_tests R (fun i hi ↦ (keep_same i hi).trans (congrFun same _).symm) a

end Domino.Motif.Bind.Rule.Lanes.Data
