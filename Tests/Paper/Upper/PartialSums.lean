module

public import Growth1324.Upper.Equations.Gaps.BackwardSteps
public import Tests.Paper.Upper.LegalWords

@[expose] public section

/-! # Partial sums, and two formulas on errors

The true functions G_t(F), and the formulas `eq:rowerror` and `eq:partialerror` in the proof of the lemma on rounding.
The unit of all errors is ε = 2^(-60). In Lean a value with a hat is the integer that it is in this unit. -/

noncomputable section
open Growth1324.Upper Finset
open scoped Classical

namespace PaperUpper

/-- G_t(F) is Z_F minus the sum of H_I Z_J over the cuts F = IJ for which J has more than t trees. If B has t trees,
then Z_•(A)B = Γ G_t(AB). Moreover U_F = G_0(F). -/
theorem partial_sums (R : Reader) :
    (∀ t F, partialSum R t F =
      free R F - (((cuts F).filter fun p => t < trees p.2).map fun p => drop R p.1 (free R p.2)).sum) ∧
    (∀ A B, free R (.node A B) = gap R (partialSum R (trees B) (A.join B))) ∧
    ∀ F, child R F = partialSum R 0 F :=
  ⟨fun _ _ => rfl, free_node_partialSum R, child_eq_partialSum R⟩

variable {N : Entries} {K : Columns}

/-- **Formula `eq:rowerror`.** Assume `StartEquations N K`. Let f̂ have values between 0 and μ at
the sites and an error of at most e there, as an approximation of f. Then for |I| ≤ 8 and every site i the error of
(Ĥ_I f̂)(i) is at most 1 + 600000 · 2^|I| μ + e ∑_g H_g(I,i). -/
theorem eq_rowerror (start : StartEquations N K) {I : Domino.Forest} (hI : size I ≤ 8) {i : Mask} (hi : Site i)
    {fHat : Mask → ℕ} {f : Mask → ℝ} {μ e : ℝ} (small : ∀ j, Site j → (fHat j : ℝ) ≤ μ * 2 ^ 60)
    (error : ∀ j, Site j → |2 ^ 60 * f j - (fHat j : ℝ)| ≤ e) :
    |2 ^ 60 * drop N.reader I f i - ((K.descend I fHat i / 2 ^ 60 : ℕ) : ℝ)| ≤
      1 + 600000 * 2 ^ size I * μ + e * ∑' g, H N.reader g I i :=
  (Gaps.descend_error start hI hi small error).trans_eq (by ring)

/-- The bound z_b = 300050 b 2^b for the error of Ẑ_F with |F| = b ≤ 9 at the sites. -/
theorem survival_error (start : StartEquations N K) (F : Domino.Forest) (hF : size F ≤ 9) (i : Mask) (hi : Site i) :
    |2 ^ 60 * free N.reader F i - (K.Y 0 F i : ℝ)| ≤ (300050 * size F * 2 ^ size F : ℝ) :=
  Gaps.survival_error start (size F) F rfl hF i hi

/-- **Formula `eq:partialerror`.** Assume `StartEquations N K`. For |F| = b ≤ 9 the error of Ĝ_t(F)
at the sites is at most 2 z_b + 600000 · 2^b + 9 with z_b = 300050 b 2^b. -/
theorem eq_partialerror (start : StartEquations N K) (F : Domino.Forest) (hF : size F ≤ 9) (t : ℕ) (i : Mask)
    (hi : Site i) :
    |2 ^ 60 * partialSum N.reader t F i - (K.part t F i : ℝ)| ≤
      (2 * (300050 * size F * 2 ^ size F) + 600000 * 2 ^ size F + 9 : ℝ) := by
  refine Gaps.part_error start hF (fun j hj i hi => ?_) t i hi
  have le : size (rear j F) ≤ size F := by
    have := size_front_rear j F
    omega
  exact (Gaps.survival_error start _ (rear j F) rfl (le.trans hF) i hi).trans (Gaps.freeError_mono le)

end PaperUpper

/-- info: 'PaperUpper.partial_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.partial_sums

/-- info: 'PaperUpper.eq_rowerror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_rowerror

/-- info: 'PaperUpper.eq_partialerror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_partialerror
