module

public import Growth1324.Upper.Equations.Gaps.Errors
public import Growth1324.Upper.Survival.Drop
public import Tests.Paper.Upper.LegalWords

@[expose] public section

/-! # The state 0

The lemma with the finite equations, and the formulas `eq:compose`, `eq:statezero` and `eq:tokenback`. -/

noncomputable section
open Growth1324.Upper Finset
open scoped Classical

namespace PaperUpper

variable (R : Reader)

/-- **Formula `eq:compose`.** -/
theorem eq_compose (k l : ℕ) (i : Mask) : fall l (fall k (up i)) = fall (k + l + 1) i := Survival.fall_fall_up k l i

/-- H⁰_F(i) is the sum of H_g(F,i) over all g with i₍g₎ = 0, and D⁰_F(i) is the same sum for D_g(F,i). The series
converge. In the library these numbers are called `rest` and `restD`. -/
theorem zero_sums (F : Domino.Forest) (i : Mask) :
    HasSum (fun g : {g // fall g i = 0} => H R g F i) (rest R F i) ∧
      HasSum (fun g : {g // fall g i = 0} => D R g F i) (restD R F i) := by
  have key : ∀ {X : ℕ → ℝ}, Summable X →
      HasSum (fun g : {g // fall g i = 0} => X g) (∑' g, if fall g i = 0 then X g else 0) := by
    intro X hX
    refine (hasSum_subtype_iff_indicator (f := X) (s := {g | fall g i = 0})).2 ?_
    refine (summable_column hX i).hasSum.congr_fun fun g => ?_
    simp [Set.indicator_apply]
  exact ⟨key (summable_H R F i), key (summable_D R F i)⟩

/-- δ_F(i). -/
def delta (F : Domino.Forest) (i : Mask) : ℝ := if F = .nil ∧ down i = 0 then R.s * (1 - R.q i) else 0

theorem near_eq (X : ℕ → Domino.Forest → Mask → ℝ) (F : Domino.Forest) (f : Mask → ℝ) (i : Mask) :
    near X F f i = ∑ g ∈ range 8 with fall g i ≠ 0, X g F i * f (fall g i) := by
  rw [near, sum_filter]
  exact sum_congr rfl fun g _ => (ite_not _ _ _).symm

/-- **Lemma (Finite equations), part (i).** The operator H_F has at most eight terms and one for the state 0. If
i₍g+1₎ ≠ 0, then the equation for D_(g+1)(F,i) contains only numbers whose words end in a state other than 0. -/
theorem lemma_statezero_i (F : Domino.Forest) (i : Mask) :
    (∀ f : Mask → ℝ, drop R F f i = ∑ g ∈ range 8 with fall g i ≠ 0, H R g F i * f (fall g i) + rest R F i * f 0) ∧
      ∀ g, fall (g + 1) i ≠ 0 → ∀ k ≤ g, fall k (up i) ≠ 0 ∧ fall (g - k) (fall k (up i)) ≠ 0 :=
  ⟨fun f => by rw [drop_split, near_eq], fun _ h _ hk => Gaps.fall_parts hk h⟩

/-- **Formula `eq:statezero`.** The sum runs over the cuts F = IJ. -/
theorem eq_statezero (F : Domino.Forest) (i : Mask) :
    restD R F i = delta R F i + R.q i * ((cuts F).map fun p =>
      ∑ g ∈ range 8 with fall g (up i) ≠ 0, D R g p.1 (up i) * rest R p.2 (fall g (up i)) +
        restD R p.1 (up i) * rest R p.2 0).sum := by
  rw [rest_equation]
  simp only [near_eq]
  rfl

/-- **Lemma (Finite equations), part (ii).** The equations for H⁰ and D⁰. -/
theorem lemma_statezero_ii :
    (∀ i, rest R .nil i = restD R .nil i) ∧
    (∀ A B i, rest R (.node A B) i = R.α * rest R (A.join B) i + restD R (.node A B) i) ∧
    ∀ F i, restD R F i = delta R F i + R.q i * ((cuts F).map fun p =>
      ∑ g ∈ range 8 with fall g (up i) ≠ 0, D R g p.1 (up i) * rest R p.2 (fall g (up i)) +
        restD R p.1 (up i) * rest R p.2 0).sum :=
  ⟨(rest_step R).1, (rest_step R).2, eq_statezero R⟩

/-- **Formula `eq:tokenback`.** The equation for Tf in terms of Γf, its case i = 511, and the reason why it computes
Tf: from every state nine opening signs lead to 511. -/
theorem eq_tokenback (f : Mask → ℝ) :
    (∀ i, token R f i = R.q i * token R f (up i) + (1 - R.q i) * gap R f (down i)) ∧
      token R f 511 = gap R f 510 ∧ ∀ i, up^[9] i = 511 :=
  ⟨token_eq R f, Gaps.token_top R f, Gaps.up_nine⟩

end PaperUpper

/-- info: 'PaperUpper.eq_compose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_compose

/-- info: 'PaperUpper.lemma_statezero_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.lemma_statezero_i

/-- info: 'PaperUpper.lemma_statezero_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.lemma_statezero_ii

/-- info: 'PaperUpper.eq_tokenback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_tokenback
