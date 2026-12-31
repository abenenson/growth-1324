module

public import Growth1324.Upper.Equations.DescentErrors
import Mathlib.Tactic.LinearCombination

/-! # The rounding errors of the gaps and of survival

`gap_error`: if stored values satisfy the equation of a gap with an argument that is known up to an error `e` at the
sites, then they are known up to `e + 6`. `survival_error` applies this once for each vertex of the forest, and
`part_error` bounds the error of the partial sums. All errors are in the unit `2^(-60)`. -/

@[expose] public section
noncomputable section
open Domino Finset
open scoped Classical

namespace Growth1324.Upper.Gaps

variable {N : Entries} {K : Columns}

/-! ## One gap -/

theorem token_top (R : Reader) (Y : Mask → ℝ) : token R Y 511 = gap R Y 510 := by
  have h := token_eq R Y 511
  have e1 : up 511 = 511 := by decide
  have e2 : down 511 = 510 := by decide
  rw [e1, e2] at h
  have pos := R.close_pos 511
  have : (1 - R.q 511) * (token R Y 511 - gap R Y 510) = 0 := by
    unfold gap
    linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left pos.ne')

theorem up_nine (i : Mask) : up^[9] i = 511 := by
  revert i
  decide +kernel

/-- One gap. The stored values satisfy their equation up to the roundings. -/
theorem gap_error {n : ℕ} {F : Domino.Forest} {f : Mask → ℕ} {f' : Mask → ℝ} {e : ℝ}
    (h : ∀ i, Site i → K.Y n F i = K.gapOf N n F (f i) i) (he : ∀ i, Site i → |unit * f' i - f i| ≤ e) (i : Mask)
    (hi : Site i) : |unit * gap N.reader f' i - K.Y n F i| ≤ e + 6 := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans (he 0 site_zero)
  obtain ⟨m, hm, top⟩ := (univ.filter Site).exists_max_image (fun i => |unit * gap N.reader f' i - K.Y n F i|)
    ⟨0, by simp [site_zero]⟩
  have hm : Site m := (mem_filter.1 hm).2
  let G := |unit * gap N.reader f' m - K.Y n F m|
  have G0 : 0 ≤ G := abs_nonneg _
  have all : ∀ i, Site i → |unit * gap N.reader f' i - K.Y n F i| ≤ G := fun i hi =>
    top i (mem_filter.2 ⟨mem_univ i, hi⟩)
  have tokens : ∀ k i, up^[k] i = 511 → |unit * token N.reader f' i - K.token N n F k i| ≤ G + 2.1 := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have hi : i = 511 := hi
      rw [hi, token_top]
      exact (all 510 (show Site 510 from rfl)).trans (by linarith)
    | succ k ih =>
      intro i hi
      have x := ih (up i) (by rwa [Function.iterate_succ_apply] at hi)
      have y := all (down i) (site_down i)
      have q0 := (N.reader.q_pos i).le
      have q1 := (N.reader.close_pos i).le
      have q2 := N.q_bound i
      have round := div_table_bounds (K.token N n F k (up i) * N.q i + K.Y n F (down i) * (2 ^ 26 - N.q i))
      have cast : ((2 ^ 26 - N.q i : ℕ) : ℝ) = 2 ^ 26 - N.q i := by
        rw [Nat.cast_sub (by have := N.q_le i; omega)]
        norm_num
      have value : ((K.token N n F k (up i) * N.q i + K.Y n F (down i) * (2 ^ 26 - N.q i) : ℕ) : ℝ) / 2 ^ 26 =
          N.reader.q i * K.token N n F k (up i) + (1 - N.reader.q i) * K.Y n F (down i) := by
        change _ = (N.q i : ℝ) / 2 ^ 26 * _ + (1 - (N.q i : ℝ) / 2 ^ 26) * _
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, cast]
        field_simp
      rw [value] at round
      have true_token : token N.reader f' i = N.reader.q i * token N.reader f' (up i) +
          (1 - N.reader.q i) * gap N.reader f' (down i) := token_eq N.reader f' i
      change |_ - ((_ / 2 ^ 26 : ℕ) : ℝ)| ≤ _
      rw [abs_le] at x y ⊢
      have a1 := mul_le_mul_of_nonneg_left x.1 q0
      have a2 := mul_le_mul_of_nonneg_left x.2 q0
      have a3 := mul_le_mul_of_nonneg_left y.1 q1
      have a4 := mul_le_mul_of_nonneg_left y.2 q1
      rw [true_token]
      constructor <;> linarith [round.1, round.2]
  have one : ∀ i, Site i → |unit * gap N.reader f' i - K.Y n F i| ≤
      N.reader.α * e + N.reader.s * (G + 2.1) + 1 := by
    intro i hi
    have x := tokens 9 i (up_nine i)
    have y := he i hi
    have s0 := N.reader.s_pos.le
    have a0 := N.reader.α_pos.le
    have round := div_table_bounds (f i * N.α + K.token N n F 9 i * N.s)
    have value : ((f i * N.α + K.token N n F 9 i * N.s : ℕ) : ℝ) / 2 ^ 26 =
        N.reader.α * f i + N.reader.s * K.token N n F 9 i := by
      rw [N.α_eq]
      change _ = _ + (N.s : ℝ) / 2 ^ 26 * _
      push_cast
      ring
    rw [value] at round
    rw [h i hi]
    change |unit * (N.reader.α * f' i + N.reader.s * token N.reader f' i) - ((_ / 2 ^ 26 : ℕ) : ℝ)| ≤ _
    rw [abs_le] at x y ⊢
    have a1 := mul_le_mul_of_nonneg_left x.1 s0
    have a2 := mul_le_mul_of_nonneg_left x.2 s0
    have a3 := mul_le_mul_of_nonneg_left y.1 a0
    have a4 := mul_le_mul_of_nonneg_left y.2 a0
    constructor <;> linarith [round.1, round.2]
  have closing : G ≤ e + 6 := by
    have h : G ≤ N.reader.α * e + N.reader.s * (G + 2.1) + 1 := one m hm
    have total := N.s_add
    have a0 := N.α_bounds.1
    have hs : N.reader.s = 1 - N.reader.α := by linarith
    rw [hs] at h
    by_contra big
    have := mul_le_mul_of_nonneg_right a0 (show (0 : ℝ) ≤ G - e - 2.1 by linarith)
    linarith
  exact (all i hi).trans closing

/-! ## Survival -/

/-- The error of the survival values of a forest with `m` vertices. -/
def freeError (m : ℕ) : ℝ := 300050 * m * 2 ^ m

theorem freeError_mono {m n : ℕ} (h : m ≤ n) : freeError m ≤ freeError n := by
  have a : (m : ℝ) ≤ n := by exact_mod_cast h
  have b : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
  unfold freeError
  gcongr

/-- What is taken away, cut by cut. -/
theorem taken_eq (t : ℕ) (F : Domino.Forest) (i : Mask) :
    K.taken t F i = ∑ j ∈ Ioc t (trees F), K.descend (front j F) (K.Y 0 (rear j F)) i / 2 ^ 60 := by
  unfold Columns.taken
  by_cases h : t < trees F
  · have index : Ioc t (trees F) = insert (trees F) (Ioo t (trees F)) := by
      ext j
      simp only [mem_Ioc, mem_Ioo, mem_insert]
      omega
    rw [index, sum_insert (by simp), front_of_trees_le le_rfl, rear_of_trees_le le_rfl, ite_eq_left h]
  · rw [ite_eq_right h, Ioo_eq_empty_of_le (not_lt.1 h), Ioc_eq_empty_of_le (not_lt.1 h)]
    rfl

/-- A partial sum, from the errors of the survival values of all right parts. -/
theorem part_error (start : StartEquations N K) {F : Domino.Forest} (hF : size F ≤ 9)
    (known : ∀ j ≤ trees F, ∀ i, Site i →
      |unit * free N.reader (rear j F) i - K.Y 0 (rear j F) i| ≤ freeError (size F)) (t : ℕ) (i : Mask) (hi : Site i) :
    |unit * partialSum N.reader t F i - K.part t F i| ≤ 2 * freeError (size F) + 600000 * 2 ^ size F + 9 := by
  have u0 := unit_pos
  have z0 : 0 ≤ freeError (size F) := by unfold freeError; positivity
  have one : ∀ j ∈ Ioc t (trees F), |unit * drop N.reader (front j F) (free N.reader (rear j F)) i -
      ((K.descend (front j F) (K.Y 0 (rear j F)) i / 2 ^ 60 : ℕ) : ℝ)| ≤
      1 + 600000 * 2 ^ size F * (1 / 2) ^ j + freeError (size F) * ∑' g, H N.reader g (front j F) i := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_Ioc.1 hj
    have right := le_size_rear h2
    have total := size_front_rear j F
    have values : ∀ i, Site i → (K.Y 0 (rear j F) i : ℝ) ≤ 1 * unit := by
      intro i hi
      have : (K.Y 0 (rear j F) i : ℝ) ≤ 2 ^ 60 := by
        exact_mod_cast start.Y_le 0 (rear j F) i (by norm_num) (by omega) hi
      rwa [one_mul]
    refine (descend_error start (by omega) hi values (known j h2)).trans ?_
    have power : (2 : ℝ) ^ size (front j F) ≤ 2 ^ size F * (1 / 2) ^ j := by
      have e : (2 : ℝ) ^ size F * (1 / 2) ^ size (rear j F) = 2 ^ size (front j F) := by
        rw [← total, pow_add, mul_assoc, ← mul_pow]
        norm_num
      rw [← e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) right) (by positivity)
    linarith
  have few : (((Ioc t (trees F)).card : ℕ) : ℝ) ≤ 9 := by
    have : (Ioc t (trees F)).card ≤ 9 := by
      rw [Nat.card_Ioc]
      have := trees_le_size F
      omega
    exact_mod_cast this
  have geometric : ∑ j ∈ Ioc t (trees F), (1 / 2 : ℝ) ^ j ≤ 1 := by
    have e : ∀ n, ∑ j ∈ Ioc 0 n, (1 / 2 : ℝ) ^ j = 1 - (1 / 2) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [sum_Ioc_succ_top (Nat.zero_le n), ih]; ring
    calc _ ≤ ∑ j ∈ Ioc 0 (trees F), (1 / 2 : ℝ) ^ j :=
          sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le t)) fun _ _ _ => by positivity
      _ ≤ 1 := by rw [e]; linarith [show (0 : ℝ) ≤ (1 / 2) ^ trees F by positivity]
  have mass : ∑ j ∈ Ioc t (trees F), ∑' g, H N.reader g (front j F) i ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ =>
      tsum_nonneg fun g => H_nonneg N.reader g _ i).trans (mass_rows N.reader F i)
    have := (mem_Ioc.1 hj).2
    exact mem_range.2 (by omega)
  have sum : |∑ j ∈ Ioc t (trees F), (unit * drop N.reader (front j F) (free N.reader (rear j F)) i -
      ((K.descend (front j F) (K.Y 0 (rear j F)) i / 2 ^ 60 : ℕ) : ℝ))| ≤
      9 + 600000 * 2 ^ size F + freeError (size F) := by
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum one)).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    have a1 := mul_le_mul_of_nonneg_left geometric (show (0 : ℝ) ≤ 600000 * 2 ^ size F by positivity)
    have a2 := mul_le_mul_of_nonneg_left mass z0
    linarith
  have whole := known (trees F) le_rfl i hi
  rw [rear_of_trees_le le_rfl] at whole
  have e : unit * partialSum N.reader t F i - K.part t F i = (unit * free N.reader F i - K.Y 0 F i) -
      ∑ j ∈ Ioc t (trees F), (unit * drop N.reader (front j F) (free N.reader (rear j F)) i -
        ((K.descend (front j F) (K.Y 0 (rear j F)) i / 2 ^ 60 : ℕ) : ℝ)) := by
    rw [partialSum_eq, Columns.part, Nat.cast_sub (start.taken_le t F i hF hi), taken_eq, sum_sub_distrib, ← mul_sum,
      Pi.sub_apply, Finset.sum_apply]
    push_cast
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

/-- The survival values at the sites. -/
theorem survival_error (start : StartEquations N K) (m : ℕ) : ∀ F, size F = m → size F ≤ 9 → ∀ i, Site i →
    |unit * free N.reader F i - K.Y 0 F i| ≤ freeError m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro F hm hF i hi
    by_cases h : F = .nil
    · subst h
      rw [free_nil, start.Y_nil i hi, ← hm]
      norm_num [unit, freeError, size]
    · have e := root_unroot h
      set t := trees F - 1
      set E := unroot F
      have small : size E + 1 = m := by rw [← hm, ← e, size_root]
      have ht : t ≤ trees E := by
        have a : trees (root t E) = trees (rear t E) + 1 := rfl
        have b := trees_rear t E
        rw [e] at a
        have c : t = trees F - 1 := rfl
        omega
      have known : ∀ j ≤ trees E, ∀ i, Site i →
          |unit * free N.reader (rear j E) i - K.Y 0 (rear j E) i| ≤ freeError (size E) := by
        intro j _ i hi
        have := size_rear_le j E
        exact (ih (size (rear j E)) (by omega) _ rfl (by omega) i hi).trans (freeError_mono this)
      have parts := part_error start (by omega) known t
      rw [← e, free_root]
      refine (gap_error (fun i hi => start.Y_root t E i (by omega) ht hi) parts i hi).trans ?_
      have p : (1 : ℝ) ≤ 2 ^ size E := one_le_pow₀ (by norm_num)
      rw [← small]
      unfold freeError
      push_cast
      rw [pow_succ]
      linarith

/-- The value at a new opening. -/
theorem child_error (start : StartEquations N K) {F : Domino.Forest} (hF : size F ≤ 9) {i : Mask} (hi : Site i) :
    |unit * child N.reader F i - K.part 0 F i| ≤ 3100000000 := by
  have known : ∀ j ≤ trees F, ∀ i, Site i →
      |unit * free N.reader (rear j F) i - K.Y 0 (rear j F) i| ≤ freeError (size F) := by
    intro j _ i hi
    have := size_rear_le j F
    exact (survival_error start _ _ rfl (by omega) i hi).trans (freeError_mono this)
  rw [child_eq_partialSum]
  refine (part_error start hF known 0 i hi).trans ?_
  have a := freeError_mono hF
  have b : (2 : ℝ) ^ size F ≤ 2 ^ 9 := pow_le_pow_right₀ (by norm_num) hF
  have c : freeError 9 = 1382630400 := by norm_num [freeError]
  rw [c] at a
  linarith

end Growth1324.Upper.Gaps
