import Growth1324.Upper.Reader.StoppedPaths.ReserveComparison

/-!
# Grouping paths by stop time

`byDepth` and `byDepthAbs` sum signed payments and absolute payments over exact
token counts. `powers` gives the equation with the iterated token operator.
-/

open Filter Topology
noncomputable section
namespace Signed.Gap.RealGap
variable {ι : Type} {α : ℚ} {B : Kernel ι} {L : Pay ι}

/-- One token, without a stop decision. -/
def token (B : Kernel ι) (L : Pay ι) (i : ι) : ℚ := act L (B i)

theorem scaleAct (c : ℚ) (r : Row ι) :
    act (fun j ↦ c * L j) r = c * act L r := by
  induction r with
  | nil => simp [act]
  | cons p r ih =>
    obtain ⟨j, w⟩ := p
    rw [act, act, ih, mul_add, mul_left_comm w c]

/-- Skip exactly k decisions, then stop. -/
theorem exactDepth (k : ℕ) (i : ι) :
    total L (later α B 1 k i) = α * (1-α)^k * iter (token B) L k i := by
  induction k generalizing i with
  | zero =>
    change trunc α B L (0+1) i = _
    have z : trunc α B L 0 = fun _ ↦ 0 := rfl
    rw [Gap.succ, step, z, zeroAct, mul_zero, add_zero, pow_zero, mul_one, iter]
  | succ k ih =>
    rw [later, branches]
    simp only [ih, scaleAct, pow_succ, iter, token]
    ac_rfl

/-- The path series is summable with its real sum given by the truncation limit. -/
theorem byDepth [Finite ι] (h : Law α B) (L : Pay ι) (i : ι) :
    HasSum (fun k ↦ (total L (later α B 1 k i) : ℝ)) (value α B (liftPay L) i) := by
  obtain ⟨K, b⟩ := envelope L
  have q : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr (by exact_mod_cast h.one)
  have lt : 1 - (α : ℝ) < 1 := sub_lt_self _ (Rat.cast_pos.mpr h.pos)
  have s : Summable (fun k ↦ (total L (later α B 1 k i) : ℝ)) := by
    refine Summable.of_abs (.of_nonneg_of_le (fun _ ↦ abs_nonneg _) ?_
      ((summable_geometric_of_lt_one q lt).mul_left (K : ℝ)))
    intro k
    rw [partition]
    simpa only [absCast, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr (tail h b k 1 i)
  apply s.hasSum_iff_tendsto_nat.mpr
  simp only [partition, Rat.cast_sub, Finset.sum_range_sub (fun n ↦ (trunc α B L n i : ℝ)),
    empty, Rat.cast_zero, sub_zero]
  exact embedded h L i

/-- Sum with the absolute value applied separately to each path. -/
theorem byDepthAbs [Finite ι] (h : Law α B) (L : Pay ι) (i : ι) :
    HasSum (fun k ↦ (((later α B 1 k i).map fun p ↦ (p.weight * L p.last).abs).sum : ℝ))
      (value α B (liftPay fun j ↦ (L j).abs) i) := by
  simp only [absSum _ (laterWeights h _ _ i)]
  exact byDepth h (fun j ↦ (L j).abs) i

/-- Geometric expansion in powers of the token operator, with no normalization of rows. -/
theorem powers [Finite ι] (h : Law α B) (L : Pay ι) (i : ι) :
    HasSum (fun k ↦ (α : ℝ) * (1 - (α : ℝ))^k * (iter (token B) L k i : ℝ))
      (value α B (liftPay L) i) := by
  simpa only [exactDepth, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_one] using
    byDepth h L i

end Signed.Gap.RealGap
