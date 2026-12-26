module

public import Tests.Lower.Copies.StoredCopies

/-! # Refused on all 512 rows: factor and budget one unit higher

Each kernel check covers 128 rows. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Real

theorem tick_refused : (List.range 512).all (splits fun c ↦ { c with tick := c.tick+1 }) = true :=
  splits_all (all_blocks (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem budget_refused : (List.range 512).all (splits fun c ↦ { c with budget := c.budget+1 }) = true :=
  splits_all (all_blocks (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

end Domino.Motif.Bind.Ticks.Real
