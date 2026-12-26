module

public import Tests.Lower.Copies.StoredCopies

/-! # Refused on all 512 rows: the source before, the source after, and the empty source

Each kernel check covers 128 rows. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Real

theorem after_refused : (List.range 512).all (splits fun c ↦ { c with source := c.source+1 }) = true :=
  splits_all (all_blocks (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem before_refused : (List.range 512).all (splits fun c ↦ { c with source := c.source-1 }) = true :=
  splits_all (all_blocks (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem empty_refused : (List.range 512).all (splits fun c ↦ { c with source := 0 }) = true :=
  splits_all (all_blocks (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- The index before or after, and the empty source, on every row. -/
theorem source_refused : (List.range 512).all (fun i ↦ splits (fun c ↦ { c with source := c.source+1 }) i &&
    (splits (fun c ↦ { c with source := c.source-1 }) i && splits (fun c ↦ { c with source := 0 }) i)) = true := by
  have a := after_refused
  have b := before_refused
  have c := empty_refused
  rw [List.all_eq_true] at a b c ⊢
  intro i hi
  rw [a i hi,b i hi,c i hi]
  rfl

end Domino.Motif.Bind.Ticks.Real
