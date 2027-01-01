module

public import Growth1324.Upper.Bound
public import Tests.Paper.Upper.LegalWords

@[expose] public section

/-! # The key inequality

The key inequality of the introduction, for the prices and the reader of the data. The propositions on the survival of
rows and on the finite check prove it. -/

noncomputable section
open Growth1324.Upper Finset
open scoped Classical

namespace PaperUpper

/-- **Key inequality.** For the prices and the reader of the data there is a constant C such that for every row x,
also with unmatched signs, and for every N the sum of W(z) over the legal words z of length N with the first row x is
at most C V(x). -/
theorem key_inequality : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x : List (Fin 2)),
    ∑ z : Fin N → Fin 4, (if LegalWord (List.ofFn z) ∧ rowOne (List.ofFn z) = x
      then weight entries.reader 0 (List.ofFn z) else 0) ≤ C * price entries.reader 0 x := by
  obtain ⟨C, hC, h⟩ := survivalStep entries.reader 7
    (passes_of_equations entries columns start_equations gap_equations)
  exact ⟨C, hC, (rowBound_iff _ _).2 h⟩

end PaperUpper

/-- info: 'PaperUpper.key_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.key_inequality
