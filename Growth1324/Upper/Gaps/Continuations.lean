import Growth1324.Upper.Gaps.StopTests

open Filter Topology Signed Signed.Gap Signed.Gap.RealGap
noncomputable section
namespace GapHistory
variable {S I : Type} {B : Kernel I} {α : ℚ}

theorem telescoping (X : I → ℝ) (n : ℕ) (i : I) :
    ∑ k ∈ Finset.range n, front α B (stop α X) k i = partialPay α B X n i := by
  simp only [increment,Finset.sum_range_sub (fun k ↦ partialPay α B X k i),
    show partialPay α B X 0 i = 0 from rfl,sub_zero]

theorem limit [Finite I] (h : Law α B) (X : I → ℝ) (i : I) :
    Tendsto (fun n ↦ partialPay α B X n i) atTop (𝓝 (value α B X i)) := by
  simpa only [telescoping] using (series h X i).tendsto_sum_nat

theorem frontLimit [Finite I] (h : Law α B) (X : I → ℝ) (n : ℕ) (i : I) :
    Tendsto (fun m ↦ front α B (partialPay α B X m) n i) atTop
      (𝓝 (front α B (value α B X) n i)) := by
  induction n generalizing i with
  | zero => exact limit h X i
  | succ n ih =>
    exact (rowLimit (Y := fun m ↦ front α B (partialPay α B X m) n) ih (B i)).const_mul _

theorem splitValue [Finite I] (h : Law α B) (X : I → ℝ) (n : ℕ) (i : I) :
    value α B X i = partialPay α B X n i + front α B (value α B X) n i := by
  have s : Tendsto (fun m ↦ n + m) atTop atTop := by
    simpa only [Nat.add_comm n] using tendsto_add_atTop_nat n
  have a : Tendsto (fun m ↦ partialPay α B X (n+m) i) atTop (𝓝 (value α B X i)) :=
    (limit h X i).comp s
  simp only [cut X n] at a
  exact tendsto_nhds_unique a ((frontLimit h X n i).const_add _)

theorem realFixed [Finite I] (h : Law α B) (X : I → ℝ) (i : I) :
    value α B X i = update α B X (value α B X) i := by
  have a := splitValue h X 1 i
  have b := increment (α := α) (B := B) X 0 i
  rw [show partialPay α B X 0 i = 0 from rfl,sub_zero] at b
  rw [← b] at a
  exact a

theorem valueBound [Finite I] (h : Law α B) {X : I → ℝ} {K : ℝ}
    (b : ∀ j, |X j| ≤ K) (i : I) : |value α B X i| ≤ K := by
  apply le_of_tendsto' (limit h X i).abs
  have a : (0 : ℝ) ≤ α := Rat.cast_nonneg.mpr h.pos.le
  have q : 0 ≤ 1-(α : ℝ) := sub_nonneg.mpr (by exact_mod_cast h.one)
  have kn := (abs_nonneg _).trans (b i)
  intro n
  induction n generalizing i with
  | zero => rw [show partialPay α B X 0 i = 0 from rfl,abs_zero]; exact kn
  | succ n ih =>
    rw [stepPay,stop]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg a,abs_of_nonneg q]
    have u := (rowBoundReal ih (B i) (h.weights i)).trans
      (mul_le_of_le_one_left kn (by exact_mod_cast h.bound i))
    refine (add_le_add (mul_le_mul_of_nonneg_left (b i) a)
      (mul_le_mul_of_nonneg_left u q)).trans ?_
    rw [sub_mul,one_mul,add_sub_cancel]

variable (E : Engine S I)

theorem before [Finite I] (ha : 0 < α) (hb : α ≤ 1) (X : I → ℝ) (n : ℕ) (i : I) :
    HasSum (fun w : List ℕ ↦ if w.length < n then stopped E α X i w else 0)
      (partialPay α (kernel E) X n i) := by
  let f := fun w : List ℕ ↦ if w.length < n then stopped E α X i w else 0
  let g := fun k ↦ if k < n then front α (kernel E) (stop α X) k i else 0
  have small : Summable f := by
    refine Summable.of_abs (.of_nonneg_of_le (fun _ ↦ abs_nonneg _) ?_
      (allAbs E ha hb X i).summable)
    intro w
    unfold f
    split
    · exact le_rfl
    rw [abs_zero]
    exact abs_nonneg _
  have outer : HasSum g (partialPay α (kernel E) X n i) := by
    have a : HasSum g (∑ k ∈ Finset.range n, g k) :=
      hasSum_sum_of_ne_finset_zero (fun k hk ↦ ite_eq_right (mt Finset.mem_range.mpr hk))
    rw [← telescoping]
    convert a using 1
    exact Finset.sum_congr rfl fun k hk ↦ (ite_eq_left (Finset.mem_range.mp hk)).symm
  let e := Equiv.sigmaFiberEquiv (List.length (α := ℕ))
  apply e.hasSum_iff.mp
  refine outer.sigma_of_hasSum ?_ (e.summable_iff.mpr small)
  intro k
  change HasSum (fun w : Words k ↦ f w.val) (g k)
  by_cases h : k < n
  · rw [show g k = _ from ite_eq_left h]
    refine (activeSum E hb (stop α X) k i).congr_fun ?_
    exact fun w ↦ ite_eq_left (w.property.symm ▸ h)
  rw [show g k = 0 from ite_eq_right h]
  convert (hasSum_zero (α := ℝ) (β := Words k)) using 1
  funext w
  exact ite_eq_right (w.property.symm ▸ h)

/-- Histories that can still pay after n continuations are exactly the
surviving prefixes paid their true continuation. -/
theorem after [Finite I] (ha : 0 < α) (hb : α ≤ 1) (X : I → ℝ) (n : ℕ) (i : I) :
    HasSum (fun w : List ℕ ↦ if n ≤ w.length then stopped E α X i w else 0)
      (collect (value α (kernel E) X) (active α (kernel E) n i)) := by
  have t := (all E ha hb X i).sub (before E ha hb X n i)
  rw [splitValue (valid E ha hb) X n,add_sub_cancel_left] at t
  rw [survivors]
  refine t.congr_fun ?_
  intro w
  by_cases h : w.length < n
  · simp [h,not_le.mpr h]
  simp [h,le_of_not_gt h]

theorem absoluteTail [Finite I] (ha : 0 < α) (hb : α ≤ 1) {X : I → ℝ} {K : ℝ}
    (b : ∀ j, |X j| ≤ K) (n : ℕ) (i : I) :
    (∑' w : List ℕ, if n ≤ w.length then |stopped E α X i w| else 0) ≤
      K * (1-(α : ℝ))^n := by
  have h := valid E ha hb
  simp only [absStopped E ha hb]
  rw [(after E ha hb (fun j ↦ |X j|) n i).tsum_eq,survivors]
  exact (le_abs_self _).trans (frontBound h
    (valueBound h (fun j ↦ by simpa only [abs_abs] using b j)) n i)

end GapHistory
