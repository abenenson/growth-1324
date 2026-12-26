module

public import Growth1324.Lower.Law.FixedSize.ForestMoment

/-! # From the turning point to a fixed size pair

The sampler uses the last gap instead of the first. For nonnegative `z` this cannot decrease the
mass because the first rate is the common baseline. Sum a geometric
majorant if every finite family with fixed sizes `(a,b)` and `a+b > 0` has total final mass at most four.
-/
@[expose] public section
namespace Domino.Motif.Frozen
open Checker.Direct.Cuts Forest Real Finset
noncomputable section

variable {m : Menu} (t : Frozen m)

def finalLog (f : Forest) :=
  t.scanLog initial.advance ((Context.gaps f ++ [f]).drop 1)

def finalMass (z : ℝ) (p : Pair) :=
  z^size p * shuffles p * exp (t.finalLog p.1.mirror) * exp (t.finalLog p.2.mirror)

theorem first_gap (f : Forest) :
    Context.gaps f ++ [f] = .nil :: (Context.gaps f ++ [f]).drop 1 := by
  cases f with
  | nil => rfl
  | node c f => rw [Context.gaps_node]; rfl

theorem before_le (f : Forest) :
    t.scanLog initial (Context.gaps f) ≤ t.finalLog f := by
  have e : t.scanLog initial (Context.gaps f ++ [f]) = log t.base + t.finalLog f := by
    rw [first_gap,scanLog]
    have h := (t.known m.empty).1
    simp only [Record.next,ite_true,Record.advance,initial,h,t.virtual]
    rfl
  let s := (Context.gaps f).foldl Record.next initial
  have last : log t.base ≤ log (t.actual (s.next f).trigger (s.next f).depth) :=
    Real.log_le_log t.positive (t.above _ _ (m.label_spec _).1 _)
  rw [scan_append,scanLog,scanLog,add_zero] at e
  unfold s at last
  linarith only [e,last]

variable {z : ℝ}

theorem mass_nn (hz : 0 ≤ z) (p : Pair) : 0 ≤ t.mass z p :=
  mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hz _) (Nat.cast_nonneg _))
    (exp_pos _).le) (exp_pos _).le

theorem terminal_le (hz : 0 ≤ z) (p : Pair) : t.mass z p ≤ t.finalMass z p :=
  mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (t.before_le _))
    (mul_nonneg (pow_nonneg hz _) (Nat.cast_nonneg _)))
    (Real.exp_le_exp.mpr (t.before_le _)) (exp_pos _).le
      (mul_nonneg (mul_nonneg (pow_nonneg hz _) (Nat.cast_nonneg _)) (exp_pos _).le)

def Small (z : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a+b → ∀ u : Finset Pair,
    (∀ p ∈ u, nodes p.1 = a ∧ nodes p.2 = b) → ∑ p ∈ u, t.finalMass z p ≤ 4

theorem level (hz : 0 ≤ z) (h : t.Small z) (n : ℕ) (hn : 0 < n) (u : Finset Pair)
    (hu : ∀ p ∈ u, size p = n) : ∑ p ∈ u, t.mass z p ≤ 4 * (1+(n:ℝ)) := by
  have top : ∀ p ∈ u, nodes p.1 ∈ range (n+1) := by
    intro p hp
    have he := hu p hp
    unfold size at he
    rw [mem_range]
    omega
  refine (sum_le_sum fun i _ ↦ t.terminal_le hz i).trans ?_
  rw [← sum_fiberwise_of_maps_to (g := fun p ↦ nodes p.1) top]
  calc
    _ ≤ ∑ _i ∈ range (n+1), (4:ℝ) := by
      refine sum_le_sum fun i hi ↦ h i (n-i) (by simp only [mem_range] at hi; omega) _ ?_
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      have hg := hu p hp
      unfold size at hg
      exact ⟨he,by omega⟩
    _ = _ := by simp; ring

private theorem only_zero {p : Pair} (h : size p = 0) : p = (.nil,.nil) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [size,nodes] at h ⊢

/-- The exponential damping absorbs the polynomial loss for the size split.
The zero-size fiber is a singleton and consumes only a finite constant. -/
theorem damped (hz : 0 ≤ z) (h : t.Small z) {δ : ℝ} (hd : 0 < δ) :
    Summable (fun p ↦ t.mass z p * exp (-(δ*size p))) := by
  let C := 4+t.mass z (.nil,.nil)
  have hc : 0 ≤ C := add_nonneg (by norm_num) (t.mass_nn hz _)
  let M (n : ℕ) := C*(1+(n:ℝ))*exp (-(δ*n))
  have hM : Summable M := by
    have e := ((Real.summable_pow_mul_exp_neg_nat_mul 0 hd).add
      (Real.summable_pow_mul_exp_neg_nat_mul 1 hd)).mul_left C
    simpa only [M,pow_zero,pow_one,one_mul,add_mul,mul_assoc,neg_mul] using e
  have bound (n : ℕ) (s : Finset Pair) (hs : ∀ p ∈ s, size p = n) :
      ∑ p ∈ s, t.mass z p ≤ C*(1+(n:ℝ)) := by
    rcases n.eq_zero_or_pos with rfl|hn
    · have sub : s ⊆ {(.nil,.nil)} := fun p hp ↦ mem_singleton.mpr (only_zero (hs p hp))
      refine (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ ↦ t.mass_nn hz p)).trans ?_
      simp [C]
    · exact (t.level hz h n hn s hs).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (t.mass_nn hz _)) (by positivity))
  refine summable_of_sum_le (c := ∑' n, M n)
    (fun p ↦ mul_nonneg (t.mass_nn hz p) (exp_pos _).le) ?_
  intro s
  refine le_trans ?_ (hM.sum_le_tsum (s.image size)
    fun n _ ↦ mul_nonneg (mul_nonneg hc (by positivity)) (exp_pos _).le)
  rw [← sum_fiberwise_of_maps_to (fun _ ↦ mem_image_of_mem size)]
  refine sum_le_sum fun n _ ↦ ?_
  have he : ∀ p ∈ s.filter (fun p ↦ size p = n), size p = n :=
    fun _ hp ↦ (mem_filter.mp hp).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (bound _ _ he) (exp_pos (-(δ*n))).le)
  rw [sum_mul]
  exact (sum_congr rfl fun i hi ↦ by rw [he i hi]).le

/-- Positive excess forces a finite family of a single size pair.
Under the series and positivity hypotheses, the family has positive total size and summed final mass greater than four. -/
theorem heavy_split {c : Curve} {N : ℝ} {ρ : m.Term → ℝ}
    (hz : 0 < z) (hp : 0 < N)
    (all : Series c size Twig.reference (fun p ↦ (nodes p.1:ℝ)) N)
    (marks : ∀ i, Series c size Twig.reference (fun p ↦ m.counts i p.1) (ρ i*N))
    (test : 0 < t.excess z (c.T c.w) ρ) :
    ∃ a b : ℕ, 0 < a+b ∧ ∃ u : Finset Pair,
      (∀ p ∈ u, nodes p.1 = a ∧ nodes p.2 = b) ∧ 4 < ∑ p ∈ u, t.finalMass z p := by
  let δ := t.excess z (c.T c.w) ρ / 4
  have hd : 0 < δ := by unfold δ; positivity
  have ge : 2*δ < t.excess z (c.T c.w) ρ := by unfold δ; linarith only [test]
  by_contra! bad
  exact t.diverges hz hp hd all marks ge (t.damped hz.le bad hd)

end
end Domino.Motif.Frozen
