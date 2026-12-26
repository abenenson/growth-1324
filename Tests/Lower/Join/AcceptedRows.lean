import Growth1324.Lower.Finite.Blocks.RepresentativePrices
import Growth1324.Lower.Finite.Prefixes.Assignment

/-! Controls that must be accepted. -/
namespace RowClient
open Domino.Motif
open Domino.Checker.Direct Domino.Checker.Direct.Cuts Domino.Checker.Direct.Cuts.Jump

-- Jumps ending at the last gap, and all eligible jumps, on short blocks.
example : terminal [0] = ∅ := by decide +kernel
example : behind [1] 1 = ∅ := by decide +kernel
example : terminal [0,0,0] = {⟨3,3⟩} := by decide +kernel
example : behind [0,0,0] 1 = {⟨2,2⟩,⟨3,3⟩} := by decide +kernel
example : terminal [0,1] = {⟨2,1⟩,⟨2,2⟩} := by decide +kernel

section Rows
variable {ι : Type} {b : Prices ι} {p : Code} {z d : ℝ} {M : ι → ℝ}

-- A2. The prefix rule needs its predecessor. This is the positive twin of R2.
example (w : Index → ι → ℝ) (prev : b.Row z d (p.take (p.length-1)) M)
    (h : ∀ t ∈ terminal p, b.Row z d (before p t) (w t)) :
    b.Row z d p (fun i ↦ M i + ∑ t ∈ terminal p, single z d p t * w t i) :=
  .unpaid w prev h
end Rows

section Bridge
variable {m : Menu} {κ : Type} [Fintype κ]

-- A4. The assignment supplies a price row for each code.
example {B : Prices κ} (A : Assignment m B) (z d : ℝ) (p : Code) :
    B.Row z d p (A.table z d p) := A.rows z d p
end Bridge
end RowClient
