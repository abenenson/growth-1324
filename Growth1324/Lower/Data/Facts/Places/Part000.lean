module

public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.PlaceSums

/-! Kept sums at places: pages 14 to 14 of 15, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem place014_ok : walkQ kept Rule.Real.nameAt positive 4000 56000 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
