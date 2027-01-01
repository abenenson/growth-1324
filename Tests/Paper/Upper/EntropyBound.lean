module

public import Tests.Paper.Upper.EntropyFormula

@[expose] public section

/-! # From the reader to L

The proposition that leads from the reader to L, with the formulas `eq:potential` and `eq:rowbound`, which are its
hypotheses, and the two formulas of its proof, `eq:gibbs` and `eq:cancel`. -/

noncomputable section
open Growth1324.Upper Finset
open Growth1324.Forest.RowLaw (W Word Law pref cyl mass prob)
open scoped Classical

namespace PaperUpper

variable (R : Reader)

/-- **Proposition (From the reader to L).** Let u, t > 0 and ω_i > 0 with `eq:potential`, and let C be a constant with
`eq:rowbound`. Then L ≤ 1 / (α s u t). -/
theorem proposition_entropybound (ω : Mask → ℝ) (u t : ℝ) (hu : 0 < u) (ht : 0 < t) (hω : ∀ i, 0 < ω i)
    (potential : ∀ i, u * R.r i * ω (up i) ≤ R.q i * ω i ∧ t * ω (down i) ≤ (1 - R.q i) * ω i)
    (C : ℝ) (bound : RowBound R C) : Growth1324.Forest.Strip.L ≤ 1 / (R.α * R.s * u * t) :=
  entropyStep R ω u t C hω hu ht (bound.pos R) (fun i => (potential i).1) (fun i => (potential i).2)
    ((rowBound_iff R C).1 bound)

variable {P : Law 4} {Q : Law 2} {hP hQ : ℝ}

/-- A word of positive probability is legal. -/
theorem EntropyLaw.legal_of_pos (law : EntropyLaw P Q hP hQ) {N : ℕ} (z : Word 4 N) (h : 0 < prob P z) :
    LegalWord (List.ofFn z) := by
  by_contra bad
  have null : (P : MeasureTheory.Measure (W 4)) (cyl z) = 0 := by
    refine MeasureTheory.measure_mono_null (fun w hw => ?_) (MeasureTheory.ae_iff.1 law.legal)
    intro all
    have e : pref N w = z := hw
    exact bad (e ▸ all N)
  exact h.ne' ((MeasureTheory.measureReal_eq_zero_iff).2 null)

/-- **Formula `eq:gibbs`.** Take 𝐰 from the entropy formula, and let C be a constant with `eq:rowbound`. Then
ℋ(𝐰_N | 𝐱_N) is at most log C plus the expected value of log V(𝐱_N) minus that of log W(𝐰_N). -/
theorem eq_gibbs (law : EntropyLaw P Q hP hQ) {C : ℝ} (bound : RowBound R C) (N : ℕ) :
    rowEntropy P N ≤ Real.log C + mean P N (fun z => Real.log (price R 0 (rowOne z))) -
      mean P N fun z => Real.log (weight R 0 z) := by
  have hC := bound.pos R
  let w (z : Word 4 N) : ℝ := if LegalWord (List.ofFn z) then weight R 0 (List.ofFn z) else 0
  let S (a : Growth1324.Forest.RowLaw.Projected N) : ℝ := C * price R 0 (List.ofFn a.2)
  have hw (z : Word 4 N) : 0 ≤ w z := by
    unfold w
    split
    · exact (Entropy.weight_pos R _ _).le
    · exact le_rfl
  have small (a : Growth1324.Forest.RowLaw.Projected N) :
      Growth1324.Forest.Entropy.push (Growth1324.Forest.RowLaw.delete 0) w a ≤ S a := by
    refine le_trans (sum_le_sum fun z _ => ?_) (bound N (List.ofFn a.2))
    by_cases e : Growth1324.Forest.RowLaw.delete 0 z = a
    · have hr : rowOne (List.ofFn z) = List.ofFn a.2 := by rw [Entropy.rowOne_letters, e]
      rw [ite_eq_left e]
      simp only [w, hr, and_true]
      exact le_rfl
    · rw [ite_eq_right e]
      split
      · exact (Entropy.weight_pos R _ _).le
      · exact le_rfl
  have supp (z : Word 4 N) (hz : 0 < prob P z) : w z = weight R 0 (List.ofFn z) := ite_eq_left (law.legal_of_pos z hz)
  have total : ∑ z : Word 4 N, prob P z = 1 := Growth1324.Forest.ProjectedEntropy.total P N
  have main := Entropy.entropy_given_le (Growth1324.Forest.RowLaw.delete 0) (p := fun z : Word 4 N => prob P z)
    (prob_nonneg P) total hw (fun a => mul_pos hC (Entropy.price_pos R 0 (List.ofFn a.2))) small
    (fun z hz => (supp z hz).symm ▸ Entropy.weight_pos R _ _)
  rw [rowEntropy_eq]
  refine main.trans_eq ?_
  have one : Real.log C = ∑ z : Word 4 N, prob P z * Real.log C := by rw [← sum_mul, total, one_mul]
  conv_rhs => rw [one]
  unfold mean
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rcases (prob_nonneg P z).eq_or_lt with e | e
  · simp [← e]
  · rw [supp z e]
    simp only
    rw [← Entropy.rowOne_letters, Real.log_mul hC.ne' (Entropy.price_pos R _ _).ne']
    ring

/-- c_*, the smallest quotient ω_j / ω_0. -/
def leastQuotient (ω : Mask → ℝ) : ℝ := least fun j => ω j / ω 0

theorem leastQuotient_pos {ω : Mask → ℝ} (hω : ∀ i, 0 < ω i) : 0 < leastQuotient ω :=
  least_pos fun j => div_pos (hω j) (hω 0)

/-- The lower bound for the weight of a word z with the second row y: W(z) ≥ c_* α^n_a u^n_c (st)^n_d V(y). -/
theorem weight_ge {ω : Mask → ℝ} {u t : ℝ} (hu : 0 < u) (ht : 0 < t) (hω : ∀ i, 0 < ω i)
    (potential : ∀ i, u * R.r i * ω (up i) ≤ R.q i * ω i ∧ t * ω (down i) ≤ (1 - R.q i) * ω i) (z : List (Fin 4)) :
    leastQuotient ω * R.α ^ z.count 0 * u ^ z.count 2 * (R.s * t) ^ z.count 3 * price R 0 (rowTwo z) ≤
      weight R 0 z := by
  have low := Entropy.weight_lower R (h := ω) (m := leastQuotient ω * ω 0) hu ht
    (fun i => (le_div_iff₀ (hω 0)).1 (least_le (fun j => ω j / ω 0) i))
    (fun i => (potential i).1) (fun i => (potential i).2) z 0
  refine le_of_mul_le_mul_right (le_of_eq_of_le ?_ low) (hω 0)
  ring

/-- Each letter occurs in 𝐰_N with the expected number N/4. -/
theorem EntropyLaw.mean_count (law : EntropyLaw P Q hP hQ) (N : ℕ) (e : Fin 4) :
    ∑ z : Word 4 N, prob P z * ((List.ofFn z).count e : ℝ) = N / 4 := by
  have one : ∀ j : Fin N, ∑ z : Word 4 N, prob P z * (if z j = e then 1 else 0) = 1 / 4 := by
    intro j
    rw [← Growth1324.Forest.RowLaw.pref_mean P fun z : Word 4 N => if z j = e then (1 : ℝ) else 0, ← law.letters j e]
    have hi : (fun x : W 4 => if pref N x j = e then (1 : ℝ) else 0) = {w | w j = e}.indicator fun _ => 1 := by
      funext x
      by_cases hx : x j.val = e <;> simp [pref, Set.indicator, hx]
    have meas : MeasurableSet {w : W 4 | w j = e} := by
      change MeasurableSet ((fun w : W 4 => w j.val) ⁻¹' {e})
      exact measurable_pi_apply j.val (measurableSet_singleton e)
    rw [hi, MeasureTheory.integral_indicator_const _ meas, smul_eq_mul, mul_one]
    rfl
  simp_rw [Entropy.count_ofFn, mul_sum]
  rw [sum_comm]
  simp_rw [one]
  simp [div_eq_mul_inv]

/-- **Formula `eq:cancel`.** Take 𝐰 from the entropy formula, let u, t > 0 and ω_i > 0 with `eq:potential`, and let C
be a constant with `eq:rowbound`. Then ℋ(𝐰_N | 𝐱_N) is at most log(C/c_*) - (N/4) log(α s u t) plus the expected value
of log V(𝐱_N) minus that of log V(𝐲_N). -/
theorem eq_cancel (law : EntropyLaw P Q hP hQ) {ω : Mask → ℝ} {u t : ℝ} (hu : 0 < u) (ht : 0 < t) (hω : ∀ i, 0 < ω i)
    (potential : ∀ i, u * R.r i * ω (up i) ≤ R.q i * ω i ∧ t * ω (down i) ≤ (1 - R.q i) * ω i)
    {C : ℝ} (bound : RowBound R C) (N : ℕ) :
    rowEntropy P N ≤ Real.log (C / leastQuotient ω) - N / 4 * Real.log (R.α * R.s * u * t) +
      mean P N (fun z => Real.log (price R 0 (rowOne z))) - mean P N fun z => Real.log (price R 0 (rowTwo z)) := by
  have hC := bound.pos R
  have hc : 0 < leastQuotient ω := leastQuotient_pos hω
  have ha := Entropy.α_pos R
  have hst : 0 < R.s * t := mul_pos R.s_pos ht
  have total : ∑ z : Word 4 N, prob P z = 1 := Growth1324.Forest.ProjectedEntropy.total P N
  have logs (z : List (Fin 4)) : Real.log (leastQuotient ω) + z.count 0 * Real.log R.α + z.count 2 * Real.log u +
      z.count 3 * Real.log (R.s * t) + Real.log (price R 0 (rowTwo z)) ≤ Real.log (weight R 0 z) := by
    have h1 := pow_pos ha (z.count 0)
    have h2 := pow_pos hu (z.count 2)
    have h3 := pow_pos hst (z.count 3)
    have h4 := Entropy.price_pos R 0 (rowTwo z)
    refine le_of_eq_of_le ?_ (Real.log_le_log (by positivity) (weight_ge R hu ht hω potential z))
    rw [Real.log_mul (by positivity) h4.ne', Real.log_mul (by positivity) h3.ne', Real.log_mul (by positivity) h2.ne',
      Real.log_mul hc.ne' h1.ne', Real.log_pow, Real.log_pow, Real.log_pow]
  have low : Real.log (leastQuotient ω) + N / 4 * Real.log R.α + N / 4 * Real.log u + N / 4 * Real.log (R.s * t) +
      mean P N (fun z => Real.log (price R 0 (rowTwo z))) ≤ mean P N fun z => Real.log (weight R 0 z) := by
    have e : ∑ z : Word 4 N, prob P z * (Real.log (leastQuotient ω) + (List.ofFn z).count 0 * Real.log R.α +
        (List.ofFn z).count 2 * Real.log u + (List.ofFn z).count 3 * Real.log (R.s * t) +
        Real.log (price R 0 (rowTwo (List.ofFn z)))) =
        Real.log (leastQuotient ω) + N / 4 * Real.log R.α + N / 4 * Real.log u + N / 4 * Real.log (R.s * t) +
          mean P N fun z => Real.log (price R 0 (rowTwo z)) := by
      simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, total, law.mean_count, one_mul]
      rfl
    rw [← e]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (logs _) (prob_nonneg P z)
  have rate : Real.log (R.α * R.s * u * t) = Real.log R.α + Real.log u + Real.log (R.s * t) := by
    rw [show R.α * R.s * u * t = R.α * u * (R.s * t) by ring, Real.log_mul (mul_pos ha hu).ne' hst.ne',
      Real.log_mul ha.ne' hu.ne']
  have gibbs := eq_gibbs R law bound N
  rw [rate, Real.log_div hC.ne' hc.ne']
  linarith

end PaperUpper

/-- info: 'PaperUpper.proposition_entropybound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.proposition_entropybound

/-- info: 'PaperUpper.eq_gibbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_gibbs

/-- info: 'PaperUpper.eq_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_cancel
