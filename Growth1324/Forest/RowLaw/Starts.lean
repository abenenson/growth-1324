module

public import Growth1324.Forest.RowLaw.Domain

@[expose] public section

/-! # Starts with continuation

Test every retained start, even those whose window continues beyond the
finite prefix. Prefix and suffix tests of the same windows telescope.
-/

noncomputable section
open MeasureTheory Set
namespace Growth1324.Forest.RowLaw

def mark {k : ℕ} (B : Set (W k)) : W k → ℝ := B.indicator fun _ ↦ 1

def tally (B : Set (W 2)) (y : W 2) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, mark B (shift j y)

def continued (i : Fin 2) (T : ℕ) (B : Set (W 2)) (x : W 4) : ℝ :=
  tally B (stream i x) (rank i x T)

variable (P : uniformLaws) (i : Fin 2) (T : ℕ) {B : Set (W 2)}

theorem continued_eq (B : Set (W 2)) :
    continued i T B = fun x ↦ ∑ t ∈ Finset.range T, mark (shift t ⁻¹' anchor i B) x := by
  classical
  funext x
  induction T with
  | zero => simp [continued, rank, tally]
  | succ T ih =>
    unfold continued tally at ih ⊢
    rw [Finset.sum_range_succ _ T, rank_succ]
    by_cases h : row (x T) = i
    · rw [ite_eq_left h, Finset.sum_range_succ, ih, ← stream_shift]
      have ho : shift T x ∈ origin i := by change row (x (T + 0)) = i; exact h
      apply congrArg (fun r : ℝ ↦ (∑ t ∈ Finset.range T, mark (shift t ⁻¹' anchor i B) x) + r)
      unfold mark indicator
      refine if_congr ?_ rfl rfl
      exact ⟨fun hb ↦ ⟨hb, ho⟩, fun hx ↦ hx.1⟩
    · have ho : shift T x ∉ origin i := by change row (x (T + 0)) ≠ i; exact h
      rw [ite_eq_right h, add_zero, ih]
      have hz : mark (shift T ⁻¹' anchor i B) x = 0 :=
        indicator_of_notMem (show x ∉ shift T ⁻¹' anchor i B from fun hx ↦ ho hx.2)
          (fun _ ↦ (1 : ℝ))
      rw [hz, add_zero]

theorem continued_integrable (hB : MeasurableSet B) :
    Integrable (continued i T B) (P.val : Measure (W 4)) := by
  rw [continued_eq]
  exact integrable_finsetSum _ fun t _ ↦ (integrable_const (1 : ℝ)).indicator
    ((measurable_anchor i hB).preimage (continuous_shift t).measurable)

theorem continued_mean (hB : MeasurableSet B) :
    (∫ x, continued i T B x ∂(P.val : Measure (W 4))) = T / 2 * mass (Q P i) B := by
  rw [continued_eq]
  have hm (t : ℕ) := (measurable_anchor i hB).preimage (continuous_shift t).measurable
  have he (t : ℕ) :
      (∫ x, mark (shift t ⁻¹' anchor i B) x ∂(P.val : Measure (W 4))) =
        mass P.val (anchor i B) := by
    unfold mark mass
    rw [integral_indicator_const _ (hm t), smul_eq_mul, mul_one]
    unfold Measure.real
    rw [← Measure.map_apply (continuous_shift t).measurable (measurable_anchor i hB),
      P.property.1.map_shift]
  change (∫ x, ∑ t ∈ Finset.range T, mark (shift t ⁻¹' anchor i B) x
    ∂(P.val : Measure (W 4))) = _
  rw [integral_finsetSum (f := fun t ↦ mark (shift t ⁻¹' anchor i B)) _
    (fun t _ ↦ (integrable_const (1 : ℝ)).indicator (hm t))]
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Q_mass P i hB]
  ring

theorem mark_bounds (B : Set (W 2)) (y : W 2) : 0 ≤ mark B y ∧ mark B y ≤ 1 := by
  classical
  by_cases hy : y ∈ B <;> simp [mark, indicator, hy]

theorem prefix_suffix (B : Set (W 2)) (y : W 2) (m : ℕ) :
    tally (shift 1 ⁻¹' B) y m - tally B y m = mark B (shift m y) - mark B y := by
  classical
  induction m with
  | zero =>
    have e : shift 0 y = y := by ext; simp [shift]
    simp [tally, e]
  | succ m ih =>
    have e : mark (shift 1 ⁻¹' B) (shift m y) = mark B (shift (m + 1) y) := by
      have eq : shift 1 (shift m y) = shift (m+1) y := by ext; simp [shift, Nat.add_assoc]
      unfold mark indicator
      refine if_congr ?_ rfl rfl
      change shift 1 (shift m y) ∈ B ↔ _
      rw [eq]
    unfold tally at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, e]
    linarith

theorem suffix_bound (hB : MeasurableSet B) :
    |(T : ℝ) / 2 * (mass (Q P i) (shift 1 ⁻¹' B) - mass (Q P i) B)| ≤ 1 := by
  let D := fun x ↦ continued i T (shift 1 ⁻¹' B) x - continued i T B x
  have hm := hB.preimage (continuous_shift 1).measurable
  have hd : Integrable D (P.val : Measure (W 4)) :=
    (continued_integrable P i T hm).sub (continued_integrable P i T hB)
  have hb (x : W 4) : -1 ≤ D x ∧ D x ≤ 1 := by
    unfold D continued
    rw [prefix_suffix]
    have hl := mark_bounds B (stream i x)
    have hr := mark_bounds B (shift (rank i x T) (stream i x))
    constructor <;> linarith
  rw [mul_sub, ← continued_mean P i T hm, ← continued_mean P i T hB,
    ← integral_sub (continued_integrable P i T hm) (continued_integrable P i T hB)]
  apply abs_le.mpr
  constructor
  · simpa using integral_mono (integrable_const (-1 : ℝ)) hd (fun x ↦ (hb x).1)
  · simpa using integral_mono hd (integrable_const (1 : ℝ)) (fun x ↦ (hb x).2)

/-- For any law in `uniformLaws` and either row i, conditioning on an initial letter in
row i and reading the signs of that row gives a stationary law. -/
theorem stationary_Q : Stationary (Q P i) := by
  apply (stationary_iff _).mpr
  intro n w
  let d := mass (Q P i) (shift 1 ⁻¹' cyl w) - prob (Q P i) w
  suffices d = 0 from sub_eq_zero.mp this
  by_contra ne
  have pos := abs_pos.mpr ne
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / |d|)
  have hb : |(m : ℝ) / 2 * d| ≤ 1 := suffix_bound P i m (clopen_cyl w).2.measurableSet
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2)] at hb
  linarith [(div_lt_iff₀ pos).mp hm]

end Growth1324.Forest.RowLaw
