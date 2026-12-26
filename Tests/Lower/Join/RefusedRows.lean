import Growth1324.Lower.Finite.Blocks.RepresentativePrices

/-! A control that must be rejected, with the mismatch named above it. A timeout or an unknown identifier does not count.
Expect exactly one error. Its accepted twin is A2 in `Tests.Lower.Join.AcceptedRows`. -/
namespace RowClient
open Domino.Checker.Direct Domino.Checker.Direct.Cuts Domino.Checker.Direct.Cuts.Jump

variable {ι : Type} {b : Prices ι} {p : Code} {z d : ℝ}

-- R2 | mismatch: The argument ... ∈ terminal p, ... Row.unpaid w h | the terminal family in the place of the predecessor
example (w : Index → ι → ℝ) (h : ∀ t ∈ terminal p, b.Row z d (before p t) (w t)) :
    b.Row z d p (fun i ↦ ∑ t ∈ terminal p, single z d p t * w t i) := .unpaid w h
end RowClient
