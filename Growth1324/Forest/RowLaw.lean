module

public import Growth1324.Forest.RowLaw.Occurrence

@[expose] public section

/-! # Stationary laws under row projection

On `uniformLaws`, finite projected counts approximate the cylinder
probabilities of each row uniformly. Equality on all binary cylinders is
therefore closed, even for laws with components missing a row.
-/

noncomputable section
open MeasureTheory Set Filter
namespace Growth1324.Forest.RowLaw

variable (i : Fin 2) {s : ℕ} (w : Word 2 s)

theorem scaled_error (P : uniformLaws) {T : ℕ} (hT : 0 < T) :
    |prob (Q P i) w - 2 / (T : ℝ) * expected P.val i T w| ≤
      2 * ((s - 1 : ℕ) : ℝ) / T := by
  obtain ⟨e, he, hs, eq⟩ := occurrence_bound i T P s
  have le : e w ≤ ((s - 1 : ℕ) : ℝ) :=
    (Finset.single_le_sum (f := e) (fun v _ ↦ he v) (Finset.mem_univ w)).trans hs
  have pos : (0 : ℝ) < T := by exact_mod_cast hT
  have h : prob (Q P i) w - 2 / (T : ℝ) * expected P.val i T w = 2 * e w / T := by
    rw [eq]
    field_simp
    ring
  rw [h, abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (he w)) pos.le)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (by norm_num)) pos.le

theorem uniform_prob_Q :
    TendstoUniformly (fun T : ℕ ↦ fun P : uniformLaws ↦ 2 / (T : ℝ) * expected P.val i T w)
      (fun P ↦ prob (Q P i) w) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨N, hn⟩ := exists_nat_gt (2 * ((s - 1 : ℕ) : ℝ) / ε)
  filter_upwards [eventually_gt_atTop N] with T hT
  intro P
  have pos : 0 < T := by omega
  have big := hn.trans (show (N : ℝ) < T by exact_mod_cast hT)
  rw [Real.dist_eq]
  refine (scaled_error i w P pos).trans_lt ?_
  rw [div_lt_iff₀ (by exact_mod_cast pos : (0 : ℝ) < T), mul_comm ε]
  exact (div_lt_iff₀ hε).mp big

/-- For either row i and any finite binary word w, condition on starting in row i
and read its signs. The probability of prefix w varies continuously with P in `uniformLaws`. -/
theorem continuous_prob_Q : Continuous fun P : uniformLaws ↦ prob (Q P i) w := by
  apply (uniform_prob_Q i w).continuous
  exact (Eventually.of_forall fun T ↦
    continuous_const.mul ((continuous_expected i T w).comp continuous_subtype_val)).frequently

/-- The admissible laws. Among laws in `domain`, the two conditioned sign
streams must agree in law on every finite prefix. -/
def matching : Set domain :=
  {P | ∀ n, ∀ v : Word 2 n, prob (Q P 0) v = prob (Q P 1) v}

theorem matching_iff (P : domain) : P ∈ matching ↔ Q P 0 = Q P 1 := by
  constructor
  · exact fun h ↦ law_ext h
  · intro h n v
    rw [h]

theorem closed_matching : IsClosed matching := by
  have hc (j : Fin 2) {n : ℕ} (v : Word 2 n) :
      Continuous fun R : domain ↦ prob (Q R j) v := by
    simpa only [Function.comp_def, toUniform] using
      (continuous_prob_Q j v).comp continuous_toUniform
  unfold matching
  simp only [ofPred_forall]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun v ↦
    isClosed_eq (hc 0 v) (hc 1 v)

/-- The image of `matching` in the space of all four-letter laws, obtained by
forgetting the proof of membership in `domain`. -/
def feasible : Set (Law 4) := Subtype.val '' matching

theorem mem_feasible_iff (P : Law 4) :
    P ∈ feasible ↔ P ∈ domain ∧ Q P 0 = Q P 1 := by
  constructor
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R.property, (matching_iff R).mp hR⟩
  · rintro ⟨h, eq⟩
    exact ⟨⟨P,h⟩, (matching_iff _).mpr eq, rfl⟩

theorem closed_feasible : IsClosed feasible :=
  closed_domain.isClosedMap_subtype_val matching closed_matching

/-- The laws in `domain` whose two conditioned row laws agree form a compact subset
of the space of four-letter laws. -/
theorem compact_feasible : IsCompact feasible := closed_feasible.isCompact

end Growth1324.Forest.RowLaw

namespace Growth1324.Forest
open RowLaw

/-- The five conditions on a four-letter law. The two forbidden
prefix conditions are grouping and closing, respectively. -/
def Admissible (P : Law 4) : Prop :=
  Stationary P ∧
  (∀ a, mass P (initialLetter a) = 1/4) ∧
  (∀ n, ∀ w : Word 4 n, badPair w → prob P w = 0) ∧
  (∀ n, ∀ w : Word 4 n, witness w → prob P w = 0) ∧
  Q P 0 = Q P 1

theorem admissible_iff_mem_feasible (P : Law 4) : Admissible P ↔ P ∈ feasible := by
  rw [mem_feasible_iff]
  constructor
  · rintro ⟨hs, hm, hg, hc, he⟩
    exact ⟨⟨hs, hm, fun n w h ↦ h.elim (hg n w) (hc n w)⟩, he⟩
  · rintro ⟨⟨hs, hm, ht⟩, he⟩
    exact ⟨hs, hm, fun n w h ↦ ht n w (.inl h), fun n w h ↦ ht n w (.inr h), he⟩

end Growth1324.Forest
