import Growth1324.Upper.Reader.StoppedPaths.Limits

/-!
# Signed comparison and the reserve to free gap

`rounded` permits a partial readout. `entrance` applies it at reserve zero
and uses the actual limiting reserve payment as input to the free gap.
`joint` permits the two finite horizons to grow independently.
-/

open Filter Topology
noncomputable section
namespace Signed.Gap.RealGap
variable {ι : Type} {α K : ℚ} {B : Kernel ι} {L U Y : Pay ι} {X Z W : ι → ℝ}

/-- The omitted absolute mass has a limit with the same geometric bound. -/
theorem omittedLimit (h : Law α B) (b : ∀ j, (L j).abs ≤ K) (n : ℕ) (i : ι) :
    ∃ t : ℝ, Tendsto (fun m ↦
      (((later α B m n i).map fun p ↦ (p.weight * L p.last).abs).sum : ℝ)) atTop (𝓝 t) ∧
      t ≤ (K : ℝ) * (1 - (α : ℝ)) ^ n := by
  let P : Pay ι := fun j ↦ (L j).abs
  have bp : ∀ j, (P j).abs ≤ K := by
    intro j
    rw [Rat.abs_of_nonneg (show 0 ≤ P j from Rat.abs_nonneg)]
    exact b j
  have t : Tendsto (fun m ↦ (((later α B m n i).map fun p ↦
      (p.weight * L p.last).abs).sum : ℝ)) atTop
      (𝓝 (value α B (liftPay P) i - partialPay α B (liftPay P) n i)) := by
    simp only [absSum _ (laterWeights h n _ i), partition, Rat.cast_sub, castTrunc]
    have shift : Tendsto (fun m ↦ n + m) atTop atTop := by
      simpa only [Nat.add_comm n] using tendsto_add_atTop_nat n
    exact ((converges h (constant bp) i).comp shift).sub_const _
  refine ⟨_, t, le_of_tendsto' t ?_⟩
  intro m
  simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_one] using
    (Rat.cast_le (K := ℝ)).mpr (omitted h b n m i)

theorem rowExcess (r : Row ι) (hw : ∀ p ∈ r, 0 ≤ p.2) {d : ℝ}
    (hd : ∀ j, Z j - W j ≤ d) :
    row Z r - row W r ≤ (mass r : ℝ) * d := by
  induction r with
  | nil => simp [row, mass]
  | cons p r ih =>
    obtain ⟨j, w⟩ := p
    have hn : (0 : ℝ) ≤ w := Rat.cast_nonneg.mpr (hw (j, w) List.mem_cons_self)
    have e := mul_le_mul_of_nonneg_left (hd j) hn
    have t := ih (fun p hp ↦ hw p (List.mem_cons_of_mem _ hp))
    change (w : ℝ) * Z j + row Z r - ((w : ℝ) * W j + row W r) ≤ _
    rw [mass, Rat.cast_add, add_mul]
    linarith only [e, t]

/-- One-sided comparison, valid for arbitrary real signed payments. -/
theorem compareReal [Finite ι] (h : Law α B)
    (hz : ∀ i, Z i ≤ update α B X Z i) (hw : ∀ i, update α B X W i ≤ W i)
    (i : ι) : Z i ≤ W i := by
  let _ : Nonempty ι := ⟨i⟩
  obtain ⟨k, peak⟩ := Finite.exists_max (fun j ↦ Z j - W j)
  by_contra! bad
  have pos : 0 < Z k - W k := (sub_pos.mpr bad).trans_le (peak i)
  have bound : (mass (B k) : ℝ) ≤ 1 := by exact_mod_cast h.bound k
  have a : (0 : ℝ) < α := Rat.cast_pos.mpr h.pos
  have q : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr (by exact_mod_cast h.one)
  have e := (rowExcess (B k) (h.weights k) peak).trans
    (mul_le_of_le_one_left pos.le bound)
  have t := mul_le_mul_of_nonneg_left e q
  have s := hz k
  have u := hw k
  unfold update at s u
  linarith only [s, u, t, mul_pos a pos]

/-- Uniqueness among all real vectors on a finite state space. -/
theorem unique [Finite ι] (h : Law α B)
    (hz : ∀ i, Z i = update α B X Z i) (hw : ∀ i, W i = update α B X W i) :
    Z = W := by
  funext i
  exact le_antisymm (compareReal h (fun j ↦ (hz j).le) (fun j ↦ (hw j).ge) i)
    (compareReal h (fun j ↦ (hw j).le) (fun j ↦ (hz j).ge) i)

/-- No solution is needed as input to the finite rational client. -/
theorem fixed [Finite ι] (h : Law α B) (L : Pay ι) (i : ι) :
    value α B (liftPay L) i = update α B (liftPay L) (value α B (liftPay L)) i := by
  obtain ⟨K, b⟩ := envelope L
  exact bellman h (constant b) i

/-- A rational supersolution tested at an upper stop input bounds the real limit. -/
theorem dominates [Finite ι] {A : ℕ → Pay ι} (h : Law α B) (a : Approx A X K)
    (hl : ∀ i, X i ≤ liftPay U i) (hy : Super α B U Y) (i : ι) :
    value α B X i ≤ liftPay Y i := by
  apply compareReal h (fun j ↦ (bellman h a j).le) _ i
  intro j
  have r := (Rat.cast_le (K := ℝ)).mpr (hy j)
  rw [castStep] at r
  exact le_trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (hl j) (Rat.cast_nonneg.mpr h.pos.le)) _) r

/-- A stored readout need only bound the candidate on the components that are read. -/
theorem rounded [Finite ι] (h : Law α B) (hl : ∀ i, L i ≤ U i) (hy : Super α B U Y)
    {κ : Type} (read : κ → ι) (out : Pay κ) (hr : ∀ j, Y (read j) ≤ out j) (j : κ) :
    value α B (liftPay L) (read j) ≤ liftPay out j := by
  obtain ⟨K, b⟩ := envelope L
  have e : ∀ i, liftPay L i ≤ liftPay U i := fun i ↦ Rat.cast_le.mpr (hl i)
  exact (dominates h (constant b) e hy (read j)).trans (Rat.cast_le.mpr (hr j))

theorem stable (h : Law α B) (b : ∀ j, (L j - U j).abs ≤ K) (m : ℕ) (i : ι) :
    (trunc α B L m i - trunc α B U m i).abs ≤ K := by
  induction m generalizing i with
  | zero =>
    rw [empty, empty, Rat.sub_self, Rat.abs_zero]
    exact Rat.le_trans Rat.abs_nonneg (b i)
  | succ m ih =>
    rw [Gap.succ, Gap.succ]
    simpa only [splitCost] using stepDist h b ih i

variable {s : ℕ} {R : Kernel (Reserve s)} {l u y : Pay (Reserve s)}
    {G : Kernel (Boundary s)} {d z f : Pay (Boundary s)}

/-- Actual reserve-zero value, before any rounding. -/
def stopPay (α : ℚ) (R : Kernel (Reserve s)) (l : Pay (Reserve s)) (i : Boundary s) : ℝ :=
  value α R (liftPay l) (0, i)

/-- Reserve and free horizons in that order. -/
def nested (α : ℚ) (R : Kernel (Reserve s)) (l : Pay (Reserve s))
    (G : Kernel (Boundary s)) (n m : ℕ) (i : Boundary s) : ℚ :=
  trunc α G (fun j ↦ trunc α R l n (0, j)) m i

theorem reserveApprox (h : Law α R) (b : ∀ j, (l j).abs ≤ K) :
    Approx (fun n j ↦ trunc α R l n (0, j)) (stopPay α R l) K := by
  exact ⟨fun n j ↦ bounded h b n (0, j), fun j ↦ embedded h l (0, j)⟩

/-- Both horizon errors are uniform in the other horizon. -/
theorem jointError (h : Law α R) (g : Law α G) (b : ∀ j, (l j).abs ≤ K)
    (n m : ℕ) (i : Boundary s) :
    dist (nested α R l G n m i : ℝ) (value α G (stopPay α R l) i) ≤
      (K : ℝ) * (1 - (α : ℝ)) ^ n + (K : ℝ) * (1 - (α : ℝ)) ^ m := by
  have a := reserveApprox h b
  refine (dist_triangle _ (partialPay α G (stopPay α R l) m i) _).trans (add_le_add ?_ ?_)
  · have t := inputLimit (α := α) (B := G) a m i
    apply le_of_tendsto (tendsto_const_nhds.dist t)
    filter_upwards [eventually_ge_atTop n] with k nk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le nk
    rw [dist_comm, Real.dist_eq]
    have e := stable g (L := fun j ↦ trunc α R l (n+r) (0, j))
      (U := fun j ↦ trunc α R l n (0, j)) (fun j ↦ tail h b n r (0, j)) m i
    simpa only [nested, absCast, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_one]
      using (Rat.cast_le (K := ℝ)).mpr e
  · rw [dist_comm, Real.dist_eq]
    exact error g a m i

/-- The product order allows arbitrary independent choices of the two horizons. -/
theorem joint (h : Law α R) (g : Law α G) (l : Pay (Reserve s)) (i : Boundary s) :
    Tendsto (fun p : ℕ × ℕ ↦ (nested α R l G p.1 p.2 i : ℝ)) atTop
      (𝓝 (value α G (stopPay α R l) i)) := by
  obtain ⟨K, b⟩ := envelope l
  rw [tendsto_iff_dist_tendsto_zero, ← prod_atTop_atTop_eq]
  have t := decayReal h K
  have u : Tendsto (fun p : ℕ × ℕ ↦ (K : ℝ) * (1 - (α : ℝ)) ^ p.1 +
      (K : ℝ) * (1 - (α : ℝ)) ^ p.2) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [zero_add, Function.comp_def] using
      (t.comp (tendsto_fst (g := (atTop : Filter ℕ)))).add
        (t.comp (tendsto_snd (f := (atTop : Filter ℕ))))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
    (fun _ ↦ dist_nonneg) (fun p ↦ jointError h g b p.1 p.2 i)

/-- The actual two limits satisfy the two equations and the two output bounds.
The free candidate is tested at d. Neither stored output is tested as a supersolution. -/
theorem entrance (h : Law α R) (hl : ∀ j, l j ≤ u j) (hy : Super α R u y)
    (hd : ∀ i, y (0, i) ≤ d i) (g : Law α G) (hz : Super α G d z)
    (hf : ∀ i, z i ≤ f i) :
    (∀ j, value α R (liftPay l) j = update α R (liftPay l) (value α R (liftPay l)) j) ∧
    (∀ i, stopPay α R l i ≤ liftPay d i) ∧
    (∀ i, value α G (stopPay α R l) i =
      update α G (stopPay α R l) (value α G (stopPay α R l)) i) ∧
    (∀ i, value α G (stopPay α R l) i ≤ liftPay f i) := by
  obtain ⟨K, b⟩ := envelope l
  have a := reserveApprox h b
  have e : ∀ i, stopPay α R l i ≤ liftPay d i :=
    rounded h hl hy (Prod.mk (0 : Fin 8)) d hd
  refine ⟨fixed h l, e, bellman g a, fun i ↦ ?_⟩
  exact (dominates g a e hz i).trans (Rat.cast_le.mpr (hf i))

end Signed.Gap.RealGap
