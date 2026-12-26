module

public import Tests.Lower.Analytic.Packed.WrongUnit
public import Tests.Lower.Analytic.Packed.MissingEntry

/-! # Controls: what the checks of the constants refuse

Requires `autoImplicit = false`. No kernel evaluation of a check happens here. `unit_refused` is a constant wrong by one
unit in each of the three kits, `entry_refused` a missing entry of `last` in each, and `size_refused` a label with one
vertex too many. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det

/-- The refusals of the constants, one kit at a time. -/
theorem kits_refused : (baseOk 19 (rootFrame 19) (lowered redKit) = false ∧ baseOk 19 flatF (lowered flatKit) = false ∧
    baseOk 1 deepF (lowered deepKit) = false) ∧ lastOk 19 (rootFrame 19) (shortened redKit) = false ∧
      lastOk 19 flatF (shortened flatKit) = false ∧ lastOk 1 deepF (shortened deepKit) = false := by
  have a := unit_refused
  have b := entry_refused
  simp only [Bool.or_eq_false_iff] at a b
  exact ⟨⟨a.1,a.2.2.1,a.2.2.2.2.1⟩,b.1,b.2.1,b.2.2⟩

end Domino.Motif.Eight.Arith.Pack
