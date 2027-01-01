module

public import Growth1324.Lower.DecoratedStacks.Tracks
public import Growth1324.Forest.EdgeBound
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

/-! Sum over runs at fixed stack, and over tracks at fixed mass. -/
namespace Growth1324.Lower.DecoratedStacks
open TreeGaps
noncomputable section

variable {r p : ℝ} {H h : ℕ} {F : Forest}

def w (r : ℝ) := (1 - r)⁻¹

def reward (r : ℝ) (c : Chain h F) := r ^ (2*N c) * w r ^ d c

theorem tensor {α β : Type} {f : α → ℕ} {g : β → ℕ} {a z : ℝ}
    (hr : 0 < r) (ha : HasSum (fun i => r ^ f i) a)
    (hz : HasSum (fun j => r ^ g j) z) :
    HasSum (fun y : α × β => r ^ (f y.1 + g y.2)) (a*z) := by
  have hf : 0 ≤ (fun i => r ^ f i) := fun i => pow_nonneg hr.le (f i)
  have hg : 0 ≤ (fun j => r ^ g j) := fun j => pow_nonneg hr.le (g j)
  have summ := Summable.mul_of_nonneg ha.summable hz.summable hf hg
  simp only [pow_add]
  exact ha.mul hz summ

theorem runs_sum (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    HasSum (fun q : Runs n => r ^ (entries n q).sum) (w r ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    change HasSum (fun _ : Unit => r ^ (0 : ℕ)) 1
    simp
  | succ n ih =>
    have g := hasSum_geometric_of_lt_one hr.le hr'
    rw [pow_succ']
    change HasSum (fun q : ℕ × Runs n => r ^ (q.1 + (entries n q.2).sum)) _
    exact tensor (f := fun i => i) (g := fun j => (entries n j).sum) hr g ih

theorem dots_sum (hr : 0 < r) (hr' : r < 1) (c : Chain h F) :
    HasSum (fun q : Decoration c => r ^ b c q) (w r ^ d c) := by
  induction c with
  | last =>
    change HasSum (fun _ : Unit => r ^ (0 : ℕ)) (w r ^ 0)
    simp
  | @step h F G s t ih =>
    have g := runs_sum hr hr' (k F G s.val)
    change HasSum (fun q : Runs (k F G s.val) × Decoration t =>
      r ^ ((entries (k F G s.val) q.1).sum + b t q.2)) (w r ^ (k F G s.val + d t))
    rw [pow_add (w r)]
    exact tensor (f := fun i => (entries (k F G s.val) i).sum) (g := b t) hr g ih

theorem reward_sum (hr : 0 < r) (hr' : r < 1) (c : Chain h F) :
    HasSum (fun q : Decoration c => r ^ (2*N c + b c q)) (reward r c) := by
  simpa only [pow_add, reward] using (dots_sum hr hr' c).mul_left (r ^ (2*N c))

structure Subcritical (r p : ℝ) : Prop where
  pos : 0 < r
  lt : r < p
  small : p < 1
  rate : Growth1324.Forest.Strip.L ≤ 1 / p^2

def majorant (D : ℕ) (r p : ℝ) (t : ℕ) : ℝ :=
  (t + 1 : ℝ) ^ (3*D-1) * (r/p)^t

theorem majorant_summable (a : Subcritical r p) (D : ℕ) :
    Summable (majorant D r p) := by
  have hp := a.pos.trans a.lt
  have pos := div_pos a.pos hp
  have lt : ‖r/p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos pos]
    exact (div_lt_one hp).mpr a.lt
  have h := summable_pow_mul_geometric_of_norm_lt_one (3*D-1) lt
  have e := (h.comp_injective (show Function.Injective (fun i : ℕ => i+1) by
    intro i j eq
    exact Nat.add_right_cancel eq)).mul_right (r/p)⁻¹
  exact e.congr fun i => by
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ, majorant]
    rw [mul_assoc, mul_inv_cancel_right₀ pos.ne']

theorem half_power (a : Subcritical r p) (t : ℕ) :
    Growth1324.Forest.Strip.L ^ ((t : ℝ)/2) ≤ (p^t)⁻¹ := by
  have hp := a.pos.trans a.lt
  refine (Real.rpow_le_rpow Growth1324.Forest.Strip.L_pos.le a.rate (by positivity : 0 ≤ (t : ℝ)/2)).trans_eq ?_
  rw [one_div, Real.inv_rpow (sq_nonneg p), ← Real.rpow_natCast_mul hp.le,
    Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]

abbrev MassClass (D : ℕ) := Σ t : ℕ, ↥(Growth1324.Forest.Cuts.B D t)

def charge (r : ℝ) {D : ℕ} (z : MassClass D) := r ^ z.1

theorem class_bound (a : Subcritical r p) {D : ℕ} (hd : 1 ≤ D) (t : ℕ) :
    (∑' y : ↥(Growth1324.Forest.Cuts.B D t), charge r (D := D) ⟨t,y⟩) ≤ majorant D r p t := by
  rw [tsum_fintype]
  simp only [charge, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  by_cases z : t = 0
  · subst t
    simp [Growth1324.Forest.EdgeBound.card_zero, majorant]
  refine (mul_le_mul_of_nonneg_right (Growth1324.Forest.EdgeBound.card_le hd t) (pow_nonneg a.pos.le t)).trans ?_
  rw [mul_assoc, majorant, div_pow, div_eq_mul_inv (r^t), mul_comm (r ^ t)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (half_power a t) (pow_nonneg a.pos.le _)) (by positivity)

theorem classes_bound (a : Subcritical r p) {D : ℕ} (hd : 1 ≤ D) :
    Summable (charge r (D := D)) ∧
    (∑' z : MassClass D, charge r z) ≤ ∑' t, majorant D r p t := by
  have nn (z : MassClass D) : 0 ≤ charge r z := pow_nonneg a.pos.le _
  have m := majorant_summable a D
  have inner := Summable.of_nonneg_of_le (fun t => tsum_nonneg (fun y => nn ⟨t,y⟩))
    (class_bound a hd) m
  have all := (summable_sigma_of_nonneg nn).mpr ⟨fun _ => (hasSum_fintype _).summable, inner⟩
  exact ⟨all, by rw [all.tsum_sigma]; exact inner.tsum_le_tsum (class_bound a hd) m⟩

def classify (z : Decorated H) : MassClass (H+2) :=
  ⟨2*N z.1 + b z.1 z.2, tracks z, tracks_mem z⟩

theorem classify_inj (H : ℕ) : Function.Injective (classify (H := H)) := by
  intro z y e
  exact tracks_injective H (congrArg (fun x : MassClass (H+2) => x.2.val) e)

theorem decorated_bound (a : Subcritical r p) (H : ℕ) :
    Summable (fun z : Decorated H => r ^ (2*N z.1 + b z.1 z.2)) ∧
    (∑' z : Decorated H, r ^ (2*N z.1 + b z.1 z.2)) ≤ ∑' t, majorant (H+2) r p t := by
  obtain ⟨summ, bound⟩ := classes_bound a (D := H+2) (by omega)
  exact ⟨summ.comp_injective (classify_inj H),
    (tsum_comp_le_tsum_of_inj summ (fun _ => pow_nonneg a.pos.le _) (classify_inj H)).trans bound⟩

theorem stack_bound (a : Subcritical r p) (H : ℕ) :
    Summable (fun c : Stack H => reward r c) ∧
    (∑' c : Stack H, reward r c) ≤ ∑' t, majorant (H+2) r p t := by
  obtain ⟨summ, bound⟩ := decorated_bound a H
  have inner := ((summable_sigma_of_nonneg (fun _ => pow_nonneg a.pos.le _)).mp summ).2
  rw [summ.tsum_sigma] at bound
  simpa only [(reward_sum a.pos (a.lt.trans a.small) _).tsum_eq] using And.intro inner bound

end
end Growth1324.Lower.DecoratedStacks
