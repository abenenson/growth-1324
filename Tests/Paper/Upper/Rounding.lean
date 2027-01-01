module

public import Growth1324.Upper.Equations.Gaps.BackwardSteps

@[expose] public section

/-! # Rounded values

The lemma on rounding. Its numbers with hats are the integers in `Columns`, in the unit ε = 2^(-60). Its hypotheses
(R1) to (R5) are the fields of `StartEquations` and `GapEquations`, and `lemma_rounding` says which field belongs to
which equation. -/

noncomputable section
open Growth1324.Upper

namespace PaperUpper

/-- The functions f̂₀, …, f̂₇ on the sites that `eq:roundback` defines for a forest B. The library stores f̂_n + 1/2, in
the unit ε. -/
def fHat (N : Entries) (K : Columns) (B : Domino.Forest) (n : ℕ) (i : Mask) : ℝ :=
  (if n = 0 then K.start N B i else K.next n B i : ℕ) / 2 ^ 60 - 1 / 2

/-- **The lemma on rounding.** `N` has the numbers s, α, q_i and r_i, multiples of 2^(-26). The other fields of
`Entries` say that 0.39 ≤ α ≤ 0.4 and q_i ≤ 0.52, and that (C1), (C2) and (C4) hold. `K` has the values with hats:
`K.C g F i` is D̂_g(F,i) at a state that is not a site and Ĥ_g(F,i) at a site, `K.c F i` is D̂⁰_F(i) or Ĥ⁰_F(i) in the
same way, `K.Y 0 F i` is Ẑ_F(i), and `K.Y n B i` for n from 1 to 7 is Ŷ_n(i). The values D̂ at the sites do not stand
in the table. They are `K.first N g F i` and `K.firstZero N F i`.

* (R1) `StartEquations.C_odd`, `C_nil` and `C_node`, with `Columns.first` for the equation of D̂_g, and `C_le`.
* (R2) `StartEquations.c_odd`, `c_nil` and `c_node`, with `Columns.firstZero` for the equation of D̂⁰_F, and `c_le` and
  `c_site`.
* (R3) `StartEquations.taken_le`, `Y_le`, `Y_nil` and `Y_root`, with `Columns.part` for Ĝ_t(F) and `Columns.gapOf` for
  the gap equation.
* (R4) `StartEquations.Y_one`, `start_nonneg` and `start_le`, and `GapEquations.Y_next`, `row_le` and `next_le`, with
  `Columns.start` for f̂₀, `Columns.next` for f̂_n, `Columns.chance` for κ_j and `Columns.power` for Ĥ^j Ŷ_n.
* (R5) `GapEquations.last`.

Then for every nonempty forest B with at most nine vertices and at every site (i) U_B - r_{ι(B)} U_{B°} ≤ f̂₀, and
(ii) Θ f̂_{n-1} ≤ f̂_n for 1 ≤ n ≤ 7. Hence (C3) holds. -/
theorem lemma_rounding (N : Entries) (K : Columns) (start : StartEquations N K) (gaps : GapEquations N K) :
    (∀ B : Domino.Forest, B ≠ .nil → size B ≤ 9 → ∀ i, Site i →
      child N.reader B i - N.reader.r (before 1 B) * child N.reader (trim B) i ≤ fHat N K B 0 i ∧
      ∀ n, 1 ≤ n → n ≤ 7 → back N.reader (fHat N K B (n - 1)) i ≤ fHat N K B n i) ∧
    Passes N.reader 7 := by
  refine ⟨fun B hB size i hi => ⟨?_, fun n h1 h7 => ?_⟩, passes_of_equations N K start gaps⟩
  · have low := Gaps.start_lower start hB size hi
    rw [fHat, ite_eq_left rfl, le_sub_iff_add_le, le_div_iff₀ (by positivity), mul_comm]
    exact low
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let f : Mask → ℕ := fun i => if m = 0 then K.start N B i else K.next m B i
    have values : ∀ i, Site i → K.Y (m + 1) B i = K.gapOf N (m + 1) B (f i) i := by
      intro i hi
      by_cases h : m = 0
      · subst h
        exact start.Y_one B i hB size hi
      · simp only [f, h, ite_false]
        exact gaps.Y_next m B i (by omega) (by omega) hB size hi
    have low := Gaps.step_lower start gaps h7 size values hi
    rw [Nat.add_sub_cancel, fHat, ite_eq_right (by omega), le_sub_iff_add_le, le_div_iff₀ (by positivity), mul_comm]
    exact low

end PaperUpper

/-- info: 'PaperUpper.lemma_rounding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.lemma_rounding
