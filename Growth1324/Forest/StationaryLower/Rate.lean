module

public import Growth1324.Forest.StationaryLower.Prefix
public import Growth1324.Forest.ProjectedEntropy.Pool

@[expose] public section

/-! # Entropy rate at a uniform phase -/

noncomputable section
open MeasureTheory Finset Filter Topology
open scoped Classical
namespace Growth1324.Forest.StationaryLower
open RowLaw ProjectedEntropy Entropy
open ReflectedEdge (avg avg_const info uniform)

variable {k m n : ℕ} {Ω : Type} [Fintype Ω] {p : ReflectedEdge.Dist Ω}
  {b : Ω → Word k m} {P : Law k}

theorem second_le {V : Type} [Fintype V] (r : Ω → V → ℝ) (hr : ∀ a w, 0 ≤ r a w) :
    H (fun w ↦ ∑ a, r a w) ≤ joint r := by
  have hp : push Prod.snd (fun z : Ω × V ↦ r z.1 z.2) = fun w ↦ ∑ a, r a w := by
    funext w
    simp [push, Fintype.sum_prod_type]
  rw [← hp, joint_eq]
  exact H_push_le Prod.snd (fun z ↦ hr z.1 z.2)

theorem mix_upper {V : Type} [Fintype V] (p : ReflectedEdge.Dist Ω) (q : Ω → V → ℝ)
    (hq : ∀ a w, 0 ≤ q a w) (ht : ∀ a, ∑ w, q a w = 1) :
    H (fun w ↦ ∑ a, p.mass a * q a w) ≤ H p.mass + avg p (fun a ↦ H (q a)) := by
  refine (second_le (fun a w ↦ p.mass a * q a w)
    (fun a w ↦ mul_nonneg (p.pos a).le (hq a w))).trans_eq ?_
  rw [chain_rule]
  simp only [Entropy.cond, ← mul_sum, ht, mul_one, row_scale, row_of_sum_one (ht _), avg]

theorem mix_bounds (p : ReflectedEdge.Dist Ω) (f : Ω → Law k) (n : ℕ) :
    avg p (fun a ↦ H (table (f a) n)) ≤ H (table (mix p f) n) ∧
    H (table (mix p f) n) ≤ H p.mass + avg p (fun a ↦ H (table (f a) n)) := by
  have eq : table (mix p f) n = fun w ↦ ∑ a, p.mass a * table (f a) n w := by
    funext w
    unfold table prob
    rw [mass_mix]
    rfl
  rw [eq]
  exact ⟨H_mix (p := fun a ↦ table (f a) n) (fun a ↦ (p.pos a).le) p.total
    (fun a ↦ nonneg (f a)) (fun a ↦ total (f a) n),
    mix_upper p (fun a ↦ table (f a) n) (fun a ↦ nonneg (f a)) (fun a ↦ total (f a) n)⟩

theorem window_le (P : Law k) {s t l : ℕ} (hs : s+t = l) (hn : t+n ≤ m) :
    H (table (P.map (shift l)) n) ≤ H (table (P.map (shift s)) m) := by
  let d : Word k m → Word k n := fun z i ↦ z ⟨t+i.val, by omega⟩
  have e : table (P.map (shift l)) n = push d (table (P.map (shift s)) m) := by
    funext w
    have hw := (clopen_cyl w).2.measurableSet
    have ht := (continuous_shift t).measurable hw
    rw [← event_push _ d w ht (fun _ ↦ Iff.rfl)]
    unfold table prob
    rw [mass_map P (continuous_shift l).measurable hw,
      mass_map P (continuous_shift s).measurable ht]
    apply congrArg (mass P)
    ext x
    simp only [Set.mem_preimage, shift_add, hs]
  rw [e]
  exact H_push_le _ (nonneg _)

theorem phase_bounds [NeZero m] (h : P = step p b P) (j : ℕ) :
    j * info p b ≤ H (table (phase m P) ((j+1)*m)) ∧
    H (table (phase m P) ((j+1)*m)) ≤ H (uniform (Fin m)).mass + (j+2 : ℝ) * info p b := by
  let u := uniform (Fin m)
  let f := fun a : Fin m ↦ P.map (shift a.val)
  have e0 : P.map (shift 0) = P := by
    apply law_ext
    intro t w
    unfold prob
    rw [mass_map P (continuous_shift 0).measurable (clopen_cyl w).2.measurableSet]
    simp [show shift (k := k) 0 = id by ext; simp [shift]]
  have em : P.map (shift m) = P := by
    apply law_ext
    intro t w
    unfold prob
    rw [mass_map P (continuous_shift m).measurable (clopen_cyl w).2.measurableSet,
      fixed_shift h (clopen_cyl w).2.measurableSet]
  obtain ⟨lo,hi⟩ := mix_bounds u f ((j+1)*m)
  constructor
  · refine le_trans ?_ lo
    rw [← avg_const u (j * info p b)]
    refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (u.pos a).le
    have e := window_le (n := j*m) (m := (j+1)*m) P
      (Nat.add_sub_of_le a.isLt.le) (by rw [Nat.succ_mul]; omega)
    rw [em, aligned h] at e
    exact e
  · refine hi.trans (add_le_add le_rfl ?_)
    rw [← avg_const u ((j+2 : ℝ) * info p b)]
    refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (u.pos a).le
    have e := window_le (n := (j+1)*m) (m := (j+2)*m) P (Nat.zero_add a.val)
      (by rw [Nat.succ_mul (j+1)]; omega)
    rw [e0, aligned h] at e
    push_cast at e
    exact e

theorem phase_rate [NeZero m] (h : P = step p b P) :
    rate (phase m P) = info p b / m := by
  have hm := NeZero.pos m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have lim := ((block_rate (phase_stationary h)).comp (multiples hm)).mul_const (m : ℝ)
  let B := H (uniform (Fin m)).mass + info p b
  rw [eq_div_iff hm'.ne']
  apply le_antisymm
  · have lt := lim.sub (tendsto_const_div_atTop_nhds_zero_nat B)
    rw [sub_zero] at lt
    apply le_of_tendsto lt
    filter_upwards [eventually_gt_atTop 0] with j hj
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    change H (table (phase m P) ((j+1)*m)) / (↑((j+1)*m : ℕ) : ℝ) * m -
      B / (↑(j+1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul, ← div_div, div_mul_cancel₀ _ hm'.ne', ← sub_div,
      div_le_iff₀ (by positivity : (0 : ℝ) < ↑(j+1 : ℕ)), Nat.cast_add, Nat.cast_one]
    unfold B
    linarith only [(phase_bounds h j).2]
  · have lt := lim.add (tendsto_const_div_atTop_nhds_zero_nat (info p b))
    rw [add_zero] at lt
    apply ge_of_tendsto lt
    filter_upwards [eventually_gt_atTop 0] with j hj
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    change _ ≤ H (table (phase m P) ((j+1)*m)) / (↑((j+1)*m : ℕ) : ℝ) * m +
      info p b / (↑(j+1 : ℕ) : ℝ)
    rw [Nat.cast_mul, ← div_div, div_mul_cancel₀ _ hm'.ne', ← add_div,
      le_div_iff₀ (by positivity : (0 : ℝ) < ↑(j+1 : ℕ)), Nat.cast_add, Nat.cast_one]
    linarith only [(phase_bounds h j).1]

end Growth1324.Forest.StationaryLower
