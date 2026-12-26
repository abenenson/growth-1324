module

public import Growth1324.Lower.Analytic.Reference.RedForests
public import Growth1324.Lower.Law.PairMass

/-! # A scalar observable for the eight child prices

`mark` assigns the sibling charges of each child list to its parent.
`account` recovers the complete logarithm by adding the omitted top-level
charges. `compare` drops them only after the full rate has been identified.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Checker.Direct.Cuts Forest Real Finset
noncomputable section

/-- The stored second forest is already reflected. Both factors use blue order. -/
def reference (p : Pair) := shuffles p * mass p.1.mirror * mass p.2.mirror

theorem price_range (f : Forest) : 1 / 2 < chosen.price f ∧ chosen.price f ≤ 1 := by
  cases f with
  | nil => norm_num [Weights.price]
  | node u f =>
    rw [Weights.classify, prices]
    generalize kind u f = k
    fin_cases k <;> norm_num

theorem mass_pos (f : Forest) : 0 < mass f := by
  induction f with
  | nil => exact zero_lt_one
  | node c f hc hf => exact mul_pos (mul_pos (positive _) hc) hf

theorem reference_nn (p : Pair) : 0 ≤ reference p := by
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mass_pos _).le) (mass_pos _).le

theorem reference_swap (p : Pair) : reference p.swap = reference p := by
  simp only [reference, shuffles, Prod.fst_swap, Prod.snd_swap]
  rw [Domino.mirror_count (cell p.2 rfl), Domino.mirror_twice, mul_right_comm]

variable {m : Menu} (t : Frozen m)

/-- Charges at the roots of a single list, including depth zero. -/
def roots : Forest → ℝ
  | nil => 0
  | node c f => t.charge f.mirror (lastDepth c) + roots f

/-- Each child list contributes once. No virtual parent is inserted. -/
def mark (b : ℝ) := events (fun c _ ↦ b - log (chosen.blue c) + roots t c)

theorem charge_nn (f : Forest) (n : ℕ) : 0 ≤ t.charge f n := by
  rw [t.depth_sum]
  exact sum_nonneg fun d _ ↦ sub_nonneg.mpr
    (log_le_log t.positive (t.above _ _ (m.label_spec f).1 d))

theorem roots_nn (f : Forest) : 0 ≤ roots t f := by
  induction f with
  | nil => exact le_rfl
  | node c f _ ih => exact add_nonneg (charge_nn t _ _) ih

/-- The exact correction for top-level roots in the marked logarithm. -/
theorem account (b : ℝ) (f : Forest) :
    mark t b f + roots t f = b * nodes f - log (mass f.mirror) +
      events (fun c p ↦ t.charge p.mirror (lastDepth c)) f := by
  induction f with
  | nil => simp [mark, events, roots, nodes, Forest.mirror, mass]
  | node c f hc hf =>
    change b - log (chosen.blue c) + roots t c + mark t b c + mark t b f +
      (t.charge f.mirror (lastDepth c) + roots t f) = _
    have e : mass (node c f).mirror = mass (c.mirror.join f.mirror) * chosen.blue c := by
      rw [Forest.mirror, mass_join, mass_join, mass, mass, Weights.blue]
      ring
    rw [e, Weights.blue, log_mul (mass_pos _).ne' (positive _).ne', mass_join,
      log_mul (mass_pos _).ne' (mass_pos _).ne', nodes, events]
    push_cast
    linarith

/-- The sum of the two internal marks on a shuffle. -/
def both (b : ℝ) (p : Pair) := mark t b p.1 + mark t b p.2

theorem change (b : ℝ) (p : Pair) {z τ : ℝ} (hz : 0 < z) (ht : 0 < τ) :
    both t b p + roots t p.1 + roots t p.2 + (t.baseline z τ - b) * size p =
      log (z / τ) * size p +
      (t.scanLog Frozen.initial (Context.gaps p.1.mirror) - log (mass p.1.mirror)) +
      (t.scanLog Frozen.initial (Context.gaps p.2.mirror) - log (mass p.2.mirror)) := by
  rw [both, Frozen.baseline, log_div (mul_pos hz t.positive).ne' ht.ne',
    log_mul hz.ne' t.positive.ne', log_div hz.ne' ht.ne', t.log_rates, t.log_rates,
    size, Nat.cast_add]
  linarith [account t b p.1, account t b p.2]

/-- Signed comparison with the sampled mass before each vertex. -/
theorem compare (b : ℝ) (p : Pair) {z τ : ℝ} (hz : 0 < z) (ht : 0 < τ) :
    τ ^ size p * reference p * exp (both t b p + (t.baseline z τ - b) * size p)
      ≤ t.mass z p := by
  calc
    _ ≤ τ ^ size p * reference p *
        exp (both t b p + roots t p.1 + roots t p.2 + (t.baseline z τ - b) * size p) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg ht.le _) (reference_nn p))
      exact exp_le_exp.mpr (by linarith [roots_nn t p.1, roots_nn t p.2])
    _ = _ := by
      rw [change t b p hz ht, exp_add, exp_add, mul_comm (log _), exp_nat_mul,
        exp_log (div_pos hz ht), div_pow, exp_sub, exp_sub, exp_log (mass_pos _),
        exp_log (mass_pos _), Frozen.mass, Frozen.before, Frozen.before, reference]
      have h := mass_pos p.1.mirror
      have k := mass_pos p.2.mirror
      field_simp

/-- All charges are bounded uniformly over arbitrary sibling lists. -/
theorem charge_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ f n, t.charge f n ≤ C := by
  let u (d : Fin 5) := log (t.upper nil d) - log t.base
  obtain ⟨K, hK⟩ := (Set.finite_range u).bddAbove
  refine ⟨5 * |K|, by positivity, fun f n ↦ ?_⟩
  rw [t.five]
  calc
    _ ≤ ∑ _d ∈ range 5, |K| := by
      apply sum_le_sum
      intro d hd
      have h : d < 5 := mem_range.mp hd
      split
      · exact (sub_le_sub_right (log_le_log (t.actual_pos f d)
          (t.context (f := f) (Promotes.empty (m.label f)) (by omega : d ≤ 4)).1) _).trans
            ((hK (Set.mem_range_self (⟨d,h⟩ : Fin 5))).trans (le_abs_self _))
      · exact abs_nonneg _
    _ = _ := by simp

/-- Absolute growth is linear even though the observable has either sign. -/
theorem mark_bound (b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : Pair, |mark t b p.1| ≤ K * size p := by
  obtain ⟨C, hC, up⟩ := charge_bound t
  let D := |log (1 / 2)|
  let K := |b| + D + C
  have hK : 0 ≤ K := by unfold K D; positivity
  have h (f : Forest) : |mark t b f + roots t f| ≤ K * nodes f := by
    induction f with
    | nil => simp [mark, events, roots, nodes]
    | node c f hc hf =>
      have hp := price_range c.mirror
      have lo : log (1 / 2) ≤ log (chosen.blue c) := log_le_log (by norm_num) hp.1.le
      have hi : log (chosen.blue c) ≤ 0 := log_nonpos (positive _).le hp.2
      change |b - log (chosen.blue c) + roots t c + mark t b c + mark t b f +
        (t.charge f.mirror (lastDepth c) + roots t f)| ≤ _
      rw [nodes, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      rw [abs_le] at hc hf ⊢
      unfold K D at *
      constructor <;> linarith [abs_nonneg (log (1 / 2)), neg_le_abs b, le_abs_self b,
        neg_le_abs (log (1 / 2)), up f.mirror (lastDepth c), charge_nn t f.mirror (lastDepth c)]
  have lower (f : Forest) : b * nodes f ≤ mark t b f := by
    induction f with
    | nil => simp [mark, events, nodes]
    | node c f hc hf =>
      change _ ≤ b - log (chosen.blue c) + roots t c + mark t b c + mark t b f
      rw [nodes, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have hi : log (chosen.blue c) ≤ 0 :=
        log_nonpos (positive _).le (price_range c.mirror).2
      linarith [roots_nn t c]
  refine ⟨K, hK, fun p ↦ le_trans ?_ (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.le_add_right (nodes p.1) (nodes p.2))) hK)⟩
  have hb : -K ≤ b := by unfold K D; linarith [neg_le_abs b, abs_nonneg (log (1 / 2))]
  rw [abs_le]
  constructor
  · rw [← neg_mul]
    exact (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)).trans (lower _)
  · linarith [(abs_le.mp (h p.1)).2, roots_nn t p.1]

/-- Strict slack for the unmarked series suffices for a signed interior sum. -/
theorem mark_summable (b : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : Summable (fun p ↦ y ^ size p * reference p)) :
    Summable (fun p ↦ x ^ size p * reference p * mark t b p.1) := by
  obtain ⟨K, hK, e⟩ := mark_bound t b
  have yp := hx.trans_lt hxy
  have hq : ‖x / y‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hx yp.le), div_lt_one yp]
    exact hxy
  obtain ⟨C, hC⟩ :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hq).summable.tendsto_atTop_zero.bddAbove_range
  refine (hy.mul_left (C * K)).of_norm_bounded fun p ↦ ?_
  have h : (size p : ℝ) * (x / y) ^ size p ≤ C := hC (Set.mem_range_self _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (mul_nonneg (pow_nonneg hx _) (reference_nn _))]
  calc
    _ ≤ x ^ size p * reference p * (K * size p) :=
      mul_le_mul_of_nonneg_left (e p) (mul_nonneg (pow_nonneg hx _) (reference_nn _))
    _ = (size p * (x / y) ^ size p) * K * (y ^ size p * reference p) := by
      rw [div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hK)
      (mul_nonneg (pow_nonneg yp.le _) (reference_nn _))

/-- Reflection gives the same interior sum for the second component. -/
theorem reflected {x J b : ℝ}
    (h : HasSum (fun p ↦ x ^ size p * reference p * mark t b p.1) J) :
    HasSum (fun p ↦ x ^ size p * reference p * both t b p) (J + J) := by
  have k : HasSum (fun p ↦ x ^ size p * reference p * mark t b p.2) J := by
    apply (Equiv.prodComm Forest Forest).hasSum_iff.mpr h |>.congr_fun
    intro p
    change _ = x ^ size p.swap * reference p.swap * mark t b p.2
    rw [size_swap, reference_swap]
  simpa only [both, mul_add] using h.add k

private theorem signed_step {u v δ : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hd : 0 < δ) (n : ℕ) (x : ℝ) :
    (v ^ n - u ^ n) * x ≤ (v - u) * (exp (x + δ * n) / δ) := by
  have hn : v ^ n - u ^ n ≤ (v - u) * n := by
    have h := abs_pow_sub_pow_le v u n
    rw [abs_of_nonneg (sub_nonneg.mpr huv), abs_of_nonneg hu,
      abs_of_nonneg (hu.trans huv), max_eq_left huv] at h
    exact (le_abs_self _).trans (h.trans (mul_le_of_le_one_right
      (mul_nonneg (sub_nonneg.mpr huv) (Nat.cast_nonneg _))
      (pow_le_one₀ (hu.trans huv) hv)))
  have he : (n : ℝ) ≤ exp (δ * n) / δ := by
    rw [le_div_iff₀ hd]
    linarith [add_one_le_exp (δ * n)]
  calc
    _ ≤ (v ^ n - u ^ n) * exp x := mul_le_mul_of_nonneg_left
      (by linarith [add_one_le_exp x]) (sub_nonneg.mpr (pow_le_pow_left₀ hu huv n))
    _ ≤ (v - u) * (exp (δ * n) / δ) * exp x :=
      mul_le_mul_of_nonneg_right (hn.trans
        (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr huv))) (exp_pos _).le
    _ = _ := by rw [exp_add]; ring

/-- The mark `both t b p` can have either sign. The bound uses `0 ≤ u ≤ v ≤ 1` and positive `z`, `τ`, `δ`. -/
private theorem step {z τ δ b : ℝ} (hz : 0 < z) (ht : 0 < τ) (hd : 0 < δ)
    (hb : t.baseline z τ - b = 2 * δ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) (p : Pair) :
    (v * τ) ^ size p * reference p * both t b p -
      (u * τ) ^ size p * reference p * both t b p ≤
      (v - u) * (t.mass z p * exp (-(δ * size p)) / δ) := by
  have he := compare t b p hz ht
  rw [hb] at he
  have h := mul_le_mul_of_nonneg_left
    (signed_step hu huv hv hd (size p) (both t b p))
    (mul_nonneg (pow_nonneg ht.le (size p)) (reference_nn p))
  calc
    _ = τ ^ size p * reference p * ((v ^ size p - u ^ size p) * both t b p) := by
      rw [mul_pow, mul_pow]
      ring
    _ ≤ _ := h
    _ = (v - u) * ((τ ^ size p * reference p * exp (both t b p + 2 * δ * size p)) *
        exp (-(δ * size p)) / δ) := by
      rw [mul_assoc (τ ^ size p * reference p) (exp _), ← exp_add,
        show both t b p + 2 * δ * size p + -(δ * size p) =
          both t b p + δ * size p by ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (exp_pos _).le) hd.le) (sub_nonneg.mpr huv)

/-- Uniform one-sided difference bound between any two interior points. -/
theorem interior_le {z τ δ b : ℝ} (hz : 0 < z) (ht : 0 < τ) (hd : 0 < δ)
    (hb : t.baseline z τ - b = 2 * δ) (small : t.Small z)
    {u v I J : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hi : HasSum (fun p ↦ (u * τ) ^ size p * reference p * mark t b p.1) I)
    (hj : HasSum (fun p ↦ (v * τ) ^ size p * reference p * mark t b p.1) J) :
    J + J - (I + I) ≤
      (v - u) * ((∑' p, t.mass z p * exp (-(δ * size p))) / δ) := by
  exact hasSum_le (step t hz ht hd hb hu huv hv) ((reflected t hj).sub (reflected t hi))
    (((t.damped hz.le small hd).hasSum.div_const δ).mul_left (v - u))

open Filter Topology

/-- The extension is only evaluated by summation strictly inside the curve.
At a flat endpoint its left derivative cannot be positive under the size bound. -/
theorem slope_nonpos {z b D : ℝ} (hz : 0 < z) (small : t.Small z) (c : Curve)
    (hb : b < t.baseline z (c.T c.w)) (strict : ∀ r, c.T (c.y r) < c.T c.w)
    (J : ℝ → ℝ) (der : HasDerivWithinAt J D (Set.Iio c.w) c.w)
    (eval : ∀ r, HasSum (fun p ↦ c.T (c.y r) ^ size p * reference p * mark t b p.1)
      (J (c.y r))) : D ≤ 0 := by
  let δ := (t.baseline z (c.T c.w) - b) / 2
  have hd : 0 < δ := half_pos (sub_pos.mpr hb)
  have he : t.baseline z (c.T c.w) - b = 2 * δ := by unfold δ; ring
  let K := (∑' p, t.mass z p * exp (-(δ * size p))) / δ
  have hj : Tendsto (fun r ↦ J (c.y r)) atTop (𝓝 (J c.w)) :=
    der.continuousWithinAt.tendsto.comp c.approach
  have hq : Tendsto c.q atTop (𝓝 1) := by
    have h := (c.flat.continuousWithinAt.tendsto.comp c.approach).div_const (c.T c.w)
    rwa [div_self c.pos.ne'] at h
  have ev (r : ℕ) : HasSum
      (fun p ↦ (c.q r * c.T c.w) ^ size p * reference p * mark t b p.1) (J (c.y r)) := by
    rw [Curve.q, div_mul_cancel₀ _ c.pos.ne']
    exact eval r
  have bound (r : ℕ) :
      J c.w + J c.w - (J (c.y r) + J (c.y r)) ≤ (1 - c.q r) * K := by
    apply le_of_tendsto_of_tendsto ((hj.add hj).sub_const _)
      ((hq.sub_const (c.q r)).mul_const K)
    have lt : c.q r < 1 := (div_lt_one c.pos).mpr (strict r)
    filter_upwards [hq.eventually (lt_mem_nhds lt)] with k hk
    exact interior_le t hz c.pos hd he small (div_nonneg (c.nn r) c.pos.le)
      (le_of_lt hk) ((div_le_one c.pos).mpr (c.upper k)) (ev r) (ev k)
  have h := (hasDerivWithinAt_iff_tendsto_slope' (by simp :
    c.w ∉ Set.Iio c.w)).mp (der.add der)
  have lim := c.stationary.mul_const K
  rw [zero_mul] at lim
  have d : D + D ≤ 0 := by
    apply le_of_tendsto_of_tendsto (h.comp c.approach) lim
    filter_upwards with r
    dsimp only [Function.comp_apply]
    rw [slope_def_field, Pi.add_apply, Pi.add_apply,
      ← neg_sub c.w (c.y r), ← neg_sub (J c.w + J c.w)
      (J (c.y r) + J (c.y r)), neg_div_neg_eq, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound r) (inv_nonneg.mpr (sub_nonneg.mpr (c.below r).le))
  linarith

/-- A positive interior-source derivative forces a heavy fixed size pair. -/
theorem heavy {z b D : ℝ} (hz : 0 < z) (c : Curve)
    (hb : b < t.baseline z (c.T c.w)) (strict : ∀ r, c.T (c.y r) < c.T c.w)
    (J : ℝ → ℝ) (der : HasDerivWithinAt J D (Set.Iio c.w) c.w)
    (eval : ∀ r, HasSum (fun p ↦ c.T (c.y r) ^ size p * reference p * mark t b p.1)
      (J (c.y r))) (pos : 0 < D) : ¬ t.Small z := by
  exact fun small ↦ pos.not_ge (slope_nonpos t hz small c hb strict J der eval)

/-- The exact pair of leaves and a longer list have distinct prices. -/
theorem exact_pair_ne : chosen.blue two ≠ chosen.blue (node nil two) := by
  change chosen.price (node nil leaf) ≠ chosen.price (node nil two)
  rw [Weights.classify, Weights.classify, prices]
  norm_num [kind, two, leaf]

/-- Reading a mixed list in red order would change its blue price. -/
theorem orientation_ne : chosen.blue (node leaf leaf) ≠ chosen.price (node leaf leaf) := by
  change chosen.price (node nil twig) ≠ chosen.price (node leaf leaf)
  rw [Weights.classify, Weights.classify, prices]
  norm_num [kind, twig, leaf]

end
end Domino.Motif.Eight
