import Growth1324.Upper.Reader.StoppedPaths.SkippedStops
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Limits of signed stopped paths

`embedded` and `absolute` concern the original list sums. `bellman` also works
for real stop inputs obtained as bounded pointwise limits of rational ones.
-/

open Filter Topology
noncomputable section
namespace Signed.Gap.RealGap
variable {ι : Type} {α K : ℚ} {B : Kernel ι} {L : Pay ι} {X : ι → ℝ}

/-- Real embedding, component by component. -/
def liftPay (L : Pay ι) (i : ι) : ℝ := L i

/-- Each occurrence of a path pays once. -/
def partialPay (α : ℚ) (B : Kernel ι) (X : ι → ℝ) (n : ℕ) (i : ι) : ℝ :=
  ((paths α B n i).map fun p ↦ (p.weight : ℝ) * X p.last).sum

/-- The limit is used only under convergence hypotheses proved below. -/
def value (α : ℚ) (B : Kernel ι) (X : ι → ℝ) (i : ι) : ℝ :=
  limUnder atTop (fun n ↦ partialPay α B X n i)

/-- A row acts by addition over all listed edges, including duplicates. -/
def row (X : ι → ℝ) (r : Row ι) : ℝ :=
  (r.map fun e ↦ (e.2 : ℝ) * X e.1).sum

/-- Real Bellman operator with rational stopping probability and token weights. -/
def update (α : ℚ) (B : Kernel ι) (X Y : ι → ℝ) (i : ι) : ℝ :=
  (α : ℝ) * X i + (1 - (α : ℝ)) * row Y (B i)

/-- The same bound works at every approximating horizon and state. -/
structure Approx (A : ℕ → Pay ι) (X : ι → ℝ) (K : ℚ) : Prop where
  bound : ∀ n i, (A n i).abs ≤ K
  tends : ∀ i, Tendsto (fun n ↦ (A n i : ℝ)) atTop (𝓝 (X i))

variable {A : ℕ → Pay ι}

theorem absCast (x : ℚ) : (x.abs : ℝ) = |(x : ℝ)| := by
  rcases le_total 0 x with hx | hx
  · rw [Rat.abs_of_nonneg hx, abs_of_nonneg (Rat.cast_nonneg.mpr hx)]
  · rw [Rat.abs_of_nonpos hx, Rat.cast_neg, abs_of_nonpos (Rat.cast_nonpos.mpr hx)]

theorem castTotal (ps : List (Path ι)) :
    (total L ps : ℝ) = (ps.map fun p ↦ (p.weight : ℝ) * liftPay L p.last).sum := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    rw [total, Rat.cast_add, Rat.cast_mul, List.map_cons, List.sum_cons, ih]
    rfl

theorem castTrunc (n : ℕ) (i : ι) :
    (trunc α B L n i : ℝ) = partialPay α B (liftPay L) n i := by
  exact castTotal (paths α B n i)

theorem castStep (Y : Pay ι) (i : ι) :
    (step α B L Y i : ℝ) = update α B (liftPay L) (liftPay Y) i := by
  have e (r : Row ι) : (act Y r : ℝ) = row (liftPay Y) r := by
    induction r with
    | nil => simp [act, row]
    | cons p r ih =>
      obtain ⟨j, w⟩ := p
      rw [act, Rat.cast_add, Rat.cast_mul, ih]
      simp [row, liftPay]
  rw [step, Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, e]
  rfl

theorem inputLimit (a : Approx A X K) (n : ℕ) (i : ι) :
    Tendsto (fun k ↦ (trunc α B (A k) n i : ℝ)) atTop (𝓝 (partialPay α B X n i)) := by
  simp only [castTrunc, partialPay]
  exact tendsto_list_sum (f := fun p : Path ι ↦ fun k ↦
    (p.weight : ℝ) * liftPay (A k) p.last) _ (fun p _ ↦ (a.tends p.last).const_mul _)

theorem rowLimit {Y : ℕ → ι → ℝ} (t : ∀ i, Tendsto (fun n ↦ Y n i) atTop (𝓝 (X i)))
    (r : Row ι) : Tendsto (fun n ↦ row (Y n) r) atTop (𝓝 (row X r)) := by
  exact tendsto_list_sum (f := fun e : ι × ℚ ↦ fun n ↦ (e.2 : ℝ) * Y n e.1)
    r (fun e _ ↦ (t e.1).const_mul _)

theorem finiteTail (h : Law α B) (a : Approx A X K) (n m : ℕ) (i : ι) :
    dist (partialPay α B X n i) (partialPay α B X (n+m) i) ≤
      (K : ℝ) * (1 - (α : ℝ)) ^ n := by
  apply le_of_tendsto' ((inputLimit a n i).dist (inputLimit a (n+m) i))
  intro k
  rw [dist_comm, Real.dist_eq]
  have e := (Rat.cast_le (K := ℝ)).mpr (tail h (a.bound k) n m i)
  simpa only [absCast, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_one] using e

theorem decayReal (h : Law α B) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c * (1 - (α : ℝ)) ^ n) atTop (𝓝 0) := by
  have pos : (0 : ℝ) < α := Rat.cast_pos.mpr h.pos
  have one : (α : ℝ) ≤ 1 := by exact_mod_cast h.one
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr one)
    (sub_lt_self (1 : ℝ) pos)
  simpa only [mul_zero] using t.const_mul c

/-- Pointwise convergence by the uniform geometric estimate. -/
theorem converges (h : Law α B) (a : Approx A X K) (i : ι) :
    Tendsto (fun n ↦ partialPay α B X n i) atTop (𝓝 (value α B X i)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_tendsto_0' _ _ (decayReal h K)
  intro n m nm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le nm
  exact finiteTail h a n r i

/-- Absolute error after n decisions. -/
theorem error (h : Law α B) (a : Approx A X K) (n : ℕ) (i : ι) :
    |value α B X i - partialPay α B X n i| ≤ (K : ℝ) * (1 - (α : ℝ)) ^ n := by
  rw [← Real.dist_eq, dist_comm]
  apply le_of_tendsto (tendsto_const_nhds.dist (converges h a i))
  filter_upwards [eventually_ge_atTop n] with m nm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le nm
  exact finiteTail h a n r i

theorem recurrence (a : Approx A X K) (n : ℕ) (i : ι) :
    partialPay α B X (n+1) i = update α B X (partialPay α B X n) i := by
  have t := inputLimit (α := α) (B := B) a (n+1) i
  simp only [Gap.succ, castStep, update] at t
  have r := rowLimit (Y := fun k ↦ liftPay (trunc α B (A k) n))
    (X := partialPay α B X n) (inputLimit a n) (B i)
  exact tendsto_nhds_unique t (((a.tends i).const_mul _).add (r.const_mul _))

/-- The equation follows from shifting the convergent sequence by one decision. -/
theorem bellman (h : Law α B) (a : Approx A X K) (i : ι) :
    value α B X i = update α B X (value α B X) i := by
  have t := (converges h a i).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, recurrence a, update] at t
  have r := rowLimit (Y := partialPay α B X) (converges h a) (B i)
  exact tendsto_nhds_unique t (tendsto_const_nhds.add (r.const_mul _))

theorem constant (b : ∀ i, (L i).abs ≤ K) : Approx (fun _ ↦ L) (liftPay L) K := by
  exact ⟨fun _ ↦ b, fun _ ↦ tendsto_const_nhds⟩

theorem envelope [Finite ι] (L : Pay ι) : ∃ K : ℚ, ∀ i, (L i).abs ≤ K := by
  obtain ⟨K, hK⟩ := Finite.bddAbove_range fun i ↦ (L i).abs
  exact ⟨K, fun i ↦ hK ⟨i, rfl⟩⟩

/-- Convergence of the embedded rational sums over the actual paths. -/
theorem embedded [Finite ι] (h : Law α B) (L : Pay ι) (i : ι) :
    Tendsto (fun n ↦ (trunc α B L n i : ℝ)) atTop (𝓝 (value α B (liftPay L) i)) := by
  obtain ⟨K, b⟩ := envelope L
  simp only [castTrunc]
  exact converges h (constant b) i

/-- Convergence before cancellation, with absolute values inside the list sum. -/
theorem absolute [Finite ι] (h : Law α B) (L : Pay ι) (i : ι) :
    Tendsto (fun n ↦ (((paths α B n i).map fun p ↦ (p.weight * L p.last).abs).sum : ℝ))
      atTop (𝓝 (value α B (liftPay fun j ↦ (L j).abs) i)) := by
  simp only [absSum _ (weights h _ i)]
  exact embedded h (fun j ↦ (L j).abs) i

end Signed.Gap.RealGap
