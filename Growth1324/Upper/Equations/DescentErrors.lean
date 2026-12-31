module

public import Growth1324.Upper.Equations.Rounded
public import Growth1324.Upper.Equations.Residuals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! # The rounding errors of the first descents

A stored number is a multiple of `2^(-60)`. This file bounds the distance between the stored values of the first
descents and the true ones, in this unit. `ends_error` treats the columns with an end state other than 0, by the number
of second-row vertices. `zero_error` treats the column with the end state 0, by the size of the forest and with the
largest error over all states. `descend_error` puts them together for a row that is applied to a function. -/

@[expose] public section
noncomputable section
open Domino Finset
open scoped Classical

namespace Growth1324.Upper

/-! ## The numbers of the reader -/

theorem Entries.α_eq (N : Entries) : N.reader.α = N.α / 2 ^ 26 := by
  have h : (N.s : ℝ) + N.α = 2 ^ 26 := by exact_mod_cast N.split
  change 1 - (N.s : ℝ) / 2 ^ 26 = _
  rw [eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  linarith

theorem Entries.α_bounds (N : Entries) : 0.39 ≤ N.reader.α ∧ N.reader.α ≤ 0.4 := by
  have low : (39 : ℝ) * 2 ^ 26 ≤ 100 * N.α := by exact_mod_cast N.α_low
  have high : (100 : ℝ) * N.α ≤ 40 * 2 ^ 26 := by exact_mod_cast N.α_high
  rw [N.α_eq]
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

theorem Entries.s_add (N : Entries) : N.reader.s + N.reader.α = 1 := by unfold Reader.α; ring

theorem Entries.q_bound (N : Entries) (i : Mask) : N.reader.q i ≤ 0.52 := by
  have h : (100 : ℝ) * N.q i ≤ 52 * 2 ^ 26 := by exact_mod_cast N.q_le i
  change (N.q i : ℝ) / 2 ^ 26 ≤ _
  rw [div_le_iff₀ (by positivity)]
  linarith

namespace Gaps

/-- The number of units in 1. -/
def unit : ℝ := 2 ^ 60

theorem unit_pos : 0 < unit := by unfold unit; positivity

/-! ## Rounding down -/

theorem cast_div_bounds (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / b - 1 ≤ ((a / b : ℕ) : ℝ) ∧ ((a / b : ℕ) : ℝ) ≤ a / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨?_, Nat.cast_div_le⟩
  have h : a < b * (a / b + 1) := Nat.lt_mul_div_succ a hb
  have h' : (a : ℝ) < b * ((a / b : ℕ) + 1) := by exact_mod_cast h
  rw [sub_le_iff_le_add, div_le_iff₀ hb']
  linarith

theorem div_unit_bounds (a : ℕ) :
    (a : ℝ) / unit - 1 ≤ ((a / 2 ^ 60 : ℕ) : ℝ) ∧ ((a / 2 ^ 60 : ℕ) : ℝ) ≤ a / unit := by
  have h := cast_div_bounds a (b := 2 ^ 60) (by positivity)
  rwa [Nat.cast_pow, Nat.cast_ofNat] at h

theorem div_table_bounds (a : ℕ) :
    (a : ℝ) / 2 ^ 26 - 1 ≤ ((a / 2 ^ 26 : ℕ) : ℝ) ∧ ((a / 2 ^ 26 : ℕ) : ℝ) ≤ a / 2 ^ 26 := by
  have h := cast_div_bounds a (b := 2 ^ 26) (by positivity)
  rwa [Nat.cast_pow, Nat.cast_ofNat] at h

/-- The error of a product from the errors of its factors. -/
theorem product_error {x x' y y' e f : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y') (h1 : |x - x'| ≤ e) (h2 : |y - y'| ≤ f) :
    |x * y - x' * y'| ≤ x * f + e * y' := by
  rw [show x * y - x' * y' = x * (y - y') + (x - x') * y' by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
  exact add_le_add (mul_le_mul_of_nonneg_left h2 hx) (mul_le_mul_of_nonneg_right h1 hy)

/-! ## Products with the numbers of the reader -/

variable {N : Entries} {K : Columns}

/-- The rounded product with `q i`: two roundings, both down. -/
theorem times_q (S : ℕ) (i : Mask) :
    N.reader.q i * (S / unit) - 2 ≤ ((S / 2 ^ 60 * N.q i / 2 ^ 26 : ℕ) : ℝ) ∧
      ((S / 2 ^ 60 * N.q i / 2 ^ 26 : ℕ) : ℝ) ≤ N.reader.q i * (S / unit) := by
  have first := div_unit_bounds S
  have second := div_table_bounds (S / 2 ^ 60 * N.q i)
  have q0 := (N.reader.q_pos i).le
  have q1 := (N.reader.q_lt i).le
  have e : ((S / 2 ^ 60 * N.q i : ℕ) : ℝ) / 2 ^ 26 = N.reader.q i * ((S / 2 ^ 60 : ℕ) : ℝ) := by
    change _ = (N.q i : ℝ) / 2 ^ 26 * _
    rw [Nat.cast_mul]
    ring
  rw [e] at second
  have low := mul_le_mul_of_nonneg_left first.1 q0
  have high := mul_le_mul_of_nonneg_left first.2 q0
  constructor <;> linarith

theorem close_eq (i : Mask) : (N.close i : ℝ) = unit * (N.reader.s * (1 - N.reader.q i)) := by
  have h : N.q i ≤ 2 ^ 26 := by have := N.q_le i; omega
  change _ = unit * ((N.s : ℝ) / 2 ^ 26 * (1 - (N.q i : ℝ) / 2 ^ 26))
  have e : ((2 ^ 26 - N.q i : ℕ) : ℝ) = 2 ^ 26 - N.q i := by rw [Nat.cast_sub h]; norm_num
  rw [Entries.close, unit, Nat.cast_mul, Nat.cast_mul, e]
  field_simp
  norm_num
  ring

/-! ## Sites -/

theorem not_site_up (i : Mask) : ¬ Site (up i) := by
  simp only [Site, up]
  omega

theorem site_down (i : Mask) : Site (down i) := down_even i

theorem site_zero : Site 0 := rfl

theorem site_fall (g : ℕ) (i : Mask) : Site (fall g i) := by
  cases g with
  | zero => rw [fall_zero]; exact down_even i
  | succ g => rw [fall_succ]; simp only [Site, double]; omega

theorem fall_of_zero (g : ℕ) : fall g 0 = 0 := by
  have h : down 0 = 0 := rfl
  apply Fin.ext
  change 2 ^ g * (down 0).val % 512 = 0
  rw [h]
  rfl

/-- A descent with a nonzero end state has nonzero states before. -/
theorem fall_parts {a g : ℕ} {i : Mask} (ha : a ≤ g) (h : fall (g + 1) i ≠ 0) :
    fall a (up i) ≠ 0 ∧ fall (g - a) (fall a (up i)) ≠ 0 := by
  have e : fall (g - a) (fall a (up i)) = fall (g + 1) i := by rw [fall_fall]; congr 1; omega
  refine ⟨fun z => h ?_, e ▸ h⟩
  rw [← e, z, fall_of_zero]

/-! ## Sums over the cuts -/

theorem size_eq_zero {F : Domino.Forest} : size F = 0 ↔ F = .nil := by
  cases F <;> simp [size]

theorem le_size_rear {j : ℕ} {F : Domino.Forest} (h : j ≤ trees F) : j ≤ size (rear j F) := by
  have := trees_le_size (rear j F)
  rwa [trees_rear, min_eq_left h] at this

theorem size_front_le (j : ℕ) (F : Domino.Forest) : size (front j F) ≤ size F := by
  have := size_front_rear j F
  omega

theorem size_rear_le (j : ℕ) (F : Domino.Forest) : size (rear j F) ≤ size F := by
  have := size_front_rear j F
  omega

/-- A geometric sum over the cuts, by the size of the right part. -/
theorem sum_pow_rear {c B : ℝ} (hc : 0 ≤ c) (h1 : c ≤ 1) (hB : (1 - c) * B = 1) (h0 : 0 ≤ B) (F : Domino.Forest) :
    ∑ j ∈ range (trees F + 1), c ^ size (rear j F) ≤ B := by
  have h : ∀ n, ∑ j ∈ range n, c ^ j ≤ B := by
    intro n
    have e : ∑ j ∈ range n, c ^ j = B * (1 - c ^ n) := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih, pow_succ]; linear_combination c ^ n * (-hB)
    rw [e]
    have := mul_nonneg h0 (pow_nonneg hc n)
    linarith
  refine (sum_le_sum fun j hj => ?_).trans (h (trees F + 1))
  exact pow_le_pow_of_le_one hc h1 (le_size_rear (by have := mem_range.1 hj; omega))

/-! ## The masses of all cuts together -/

variable (R : Reader)

theorem mass_firsts (F : Domino.Forest) (i : Mask) :
    ∑ j ∈ range (trees F + 1), ∑' g, D R g (front j F) i ≤ R.s := by
  have h := hasSum_list (cuts F) (v := fun p g => D R g p.1 i) fun p => (summable_D R p.1 i).hasSum
  rw [sum_cuts] at h
  rw [← h.tsum_eq]
  refine Real.tsum_le_of_sum_range_le (fun g => List.sum_nonneg fun x hx => ?_) fun n => ?_
  · obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    exact D_nonneg R g p.1 i
  · rw [← list_sum_comm]
    exact (prefix_masses R n).1 F i

theorem mass_rows (F : Domino.Forest) (i : Mask) :
    ∑ j ∈ range (trees F + 1), ∑' g, H R g (front j F) i ≤ 1 := by
  have h := hasSum_list (cuts F) (v := fun p g => H R g p.1 i) fun p => (summable_H R p.1 i).hasSum
  rw [sum_cuts] at h
  rw [← h.tsum_eq]
  refine Real.tsum_le_of_sum_range_le (fun g => List.sum_nonneg fun x hx => ?_) fun n => ?_
  · obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    exact H_nonneg R g p.1 i
  · rw [← list_sum_comm]
    exact (prefix_masses R n).2 F i

/-- The mass of a row by its columns. -/
theorem row_split {X : ℕ → ℝ} (hX : Summable X) (i : Mask) :
    (∑ g ∈ range 8, if fall g i = 0 then 0 else X g) + (∑' g, if fall g i = 0 then X g else 0) = ∑' g, X g := by
  have h := (hasSum_split hX (fun _ => 1) i).tsum_eq
  simp only [mul_one] at h
  exact h.symm

theorem restD_nonneg (F : Domino.Forest) (i : Mask) : 0 ≤ restD R F i :=
  tsum_nonneg fun g => by split; exacts [D_nonneg R g F i, le_rfl]

/-! ## Columns with an end state other than 0 -/

/-- One more second-row vertex. All roundings go down, so the stored values are at most the true ones. -/
theorem first_error (start : StartEquations N K) {g : ℕ}
    (odd : ∀ a ≤ g, ∀ F i, size F ≤ 8 → ¬ Site i → fall a i ≠ 0 →
      0 ≤ unit * D N.reader a F i - K.C a F i ∧ unit * D N.reader a F i - K.C a F i ≤ 4 ^ (a + 1))
    (even : ∀ a ≤ g, ∀ F i, size F ≤ 8 → Site i → fall a i ≠ 0 →
      0 ≤ unit * H N.reader a F i - K.C a F i ∧ unit * H N.reader a F i - K.C a F i ≤ 5 / 3 * (4 ^ (a + 1) + 1))
    {F : Domino.Forest} {i : Mask} (hF : size F ≤ 8) (hi : fall (g + 1) i ≠ 0) :
    0 ≤ unit * D N.reader (g + 1) F i - K.first N (g + 1) F i ∧
      unit * D N.reader (g + 1) F i - K.first N (g + 1) F i ≤ 4 ^ (g + 2) := by
  have u0 := unit_pos
  let P : ℕ → ℕ → ℝ := fun j a => K.C a (front j F) (up i) * K.C (g - a) (rear j F) (fall a (up i))
  let T : ℕ → ℕ → ℝ := fun j a =>
    D N.reader a (front j F) (up i) * H N.reader (g - a) (rear j F) (fall a (up i))
  let S : ℕ := ((cuts F).map fun p => ∑ a ∈ range (g + 1), K.C a p.1 (up i) * K.C (g - a) p.2 (fall a (up i))).sum
  have eS : (S : ℝ) = ∑ j ∈ range (trees F + 1), ∑ a ∈ range (g + 1), P j a := by
    simp only [S, P, sum_cuts]
    push_cast
    rfl
  have eD : D N.reader (g + 1) F i = N.reader.q i * ∑ j ∈ range (trees F + 1), ∑ a ∈ range (g + 1), T j a := by
    rw [D_succ, sum_cuts]
  -- one product
  have one : ∀ j, ∀ a ∈ range (g + 1), 0 ≤ unit * unit * T j a - P j a ∧ unit * unit * T j a - P j a ≤
      unit * (5 / 3 * (4 ^ (g + 1) + 1)) * D N.reader a (front j F) (up i) + unit / 2 * 4 ^ (a + 1) := by
    intro j a ha
    have ha : a ≤ g := by have := mem_range.1 ha; omega
    obtain ⟨f1, f2⟩ := fall_parts ha hi
    have s1 := (size_front_le j F).trans hF
    have s2 := (size_rear_le j F).trans hF
    have x := odd a ha (front j F) (up i) s1 (not_site_up i) f1
    have y := even (g - a) (Nat.sub_le g a) (rear j F) (fall a (up i)) s2 (site_fall a _) f2
    have half : (K.C (g - a) (rear j F) (fall a (up i)) : ℝ) ≤ unit / 2 := by
      have h : (K.C (g - a) (rear j F) (fall a (up i)) : ℝ) ≤ 2 ^ 59 := by exact_mod_cast start.C_le _ _ _ s2 f2
      refine h.trans (le_of_eq ?_)
      norm_num [unit]
    have d0 := D_nonneg N.reader a (front j F) (up i)
    have c0 : (0 : ℝ) ≤ K.C (g - a) (rear j F) (fall a (up i)) := Nat.cast_nonneg _
    have grow : (5 : ℝ) / 3 * (4 ^ (g - a + 1) + 1) ≤ 5 / 3 * (4 ^ (g + 1) + 1) := by
      have : (4 : ℝ) ^ (g - a + 1) ≤ 4 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have e : unit * unit * T j a - P j a = unit * D N.reader a (front j F) (up i) *
        (unit * H N.reader (g - a) (rear j F) (fall a (up i)) - K.C (g - a) (rear j F) (fall a (up i))) +
        (unit * D N.reader a (front j F) (up i) - K.C a (front j F) (up i)) *
          K.C (g - a) (rear j F) (fall a (up i)) := by simp only [T, P]; ring
    have p1 := mul_nonneg (mul_nonneg u0.le d0) y.1
    have p2 := mul_nonneg x.1 c0
    have q1 := mul_le_mul_of_nonneg_left (y.2.trans grow) (mul_nonneg u0.le d0)
    have q2 := mul_le_mul x.2 half c0 (by positivity)
    rw [e]
    constructor
    · linarith
    · linarith
  -- all products
  have low : (S : ℝ) ≤ unit * unit * ∑ j ∈ range (trees F + 1), ∑ a ∈ range (g + 1), T j a := by
    rw [eS]
    simp only [mul_sum]
    exact sum_le_sum fun j _ => sum_le_sum fun a ha => by have := (one j a ha).1; linarith
  have mass : ∑ j ∈ range (trees F + 1), ∑ a ∈ range (g + 1), D N.reader a (front j F) (up i) ≤ 1 := by
    have h := (prefix_masses N.reader (g + 1)).1 F (up i)
    rw [sum_cuts] at h
    exact h.trans N.reader.s_lt.le
  have geo : ∀ n, ∑ a ∈ range n, (4 : ℝ) ^ (a + 1) = 4 / 3 * (4 ^ n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  have few : ((trees F + 1 : ℕ) : ℝ) ≤ 9 := by
    have : trees F + 1 ≤ 9 := by have := trees_le_size F; omega
    exact_mod_cast this
  have high : unit * unit * ∑ j ∈ range (trees F + 1), ∑ a ∈ range (g + 1), T j a - S ≤
      unit * (23 / 3 * 4 ^ (g + 1) - 13 / 3) := by
    calc _ = ∑ j ∈ range (trees F + 1), ∑ a ∈ range (g + 1), (unit * unit * T j a - P j a) := by
          rw [eS]
          simp only [mul_sum, sum_sub_distrib]
      _ ≤ ∑ j ∈ range (trees F + 1), ∑ a ∈ range (g + 1),
          (unit * (5 / 3 * (4 ^ (g + 1) + 1)) * D N.reader a (front j F) (up i) + unit / 2 * 4 ^ (a + 1)) :=
          sum_le_sum fun j _ => sum_le_sum fun a ha => (one j a ha).2
      _ = unit * (5 / 3 * (4 ^ (g + 1) + 1)) *
            (∑ j ∈ range (trees F + 1), ∑ a ∈ range (g + 1), D N.reader a (front j F) (up i)) +
            ((trees F + 1 : ℕ) : ℝ) * (unit / 2 * (4 / 3 * (4 ^ (g + 1) - 1))) := by
          simp only [sum_add_distrib, ← mul_sum, geo, sum_const, card_range, nsmul_eq_mul]
          ring
      _ ≤ unit * (5 / 3 * (4 ^ (g + 1) + 1)) * 1 + 9 * (unit / 2 * (4 / 3 * (4 ^ (g + 1) - 1))) := by
          have p : (1 : ℝ) ≤ 4 ^ (g + 1) := one_le_pow₀ (by norm_num)
          refine add_le_add (mul_le_mul_of_nonneg_left mass (by positivity)) (mul_le_mul_of_nonneg_right few ?_)
          have : (0 : ℝ) ≤ 4 ^ (g + 1) - 1 := by linarith
          positivity
      _ = _ := by ring
  have round := times_q (N := N) S i
  have q0 := (N.reader.q_pos i).le
  have q1 := N.q_bound i
  have p : (1 : ℝ) ≤ 4 ^ (g + 1) := one_le_pow₀ (by norm_num)
  let V : ℝ := ∑ j ∈ range (trees F + 1), ∑ a ∈ range (g + 1), T j a
  have low : (S : ℝ) / unit ≤ unit * V := by
    rw [div_le_iff₀ u0]
    linarith
  have high : unit * V - S / unit ≤ 23 / 3 * 4 ^ (g + 1) - 13 / 3 := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ u0]
    linarith
  have a1 := mul_le_mul_of_nonneg_left low q0
  have a2 := mul_le_mul_of_nonneg_left high q0
  have a3 := mul_le_mul_of_nonneg_right q1 (show (0 : ℝ) ≤ 23 / 3 * 4 ^ (g + 1) - 13 / 3 by linarith)
  have eF : (K.first N (g + 1) F i : ℝ) = ((S / 2 ^ 60 * N.q i / 2 ^ 26 : ℕ) : ℝ) := rfl
  have pow2 : (4 : ℝ) ^ (g + 2) = 4 * 4 ^ (g + 1) := by ring
  rw [eD, eF, pow2]
  change 0 ≤ unit * (N.reader.q i * V) - _ ∧ unit * (N.reader.q i * V) - _ ≤ _
  constructor
  · linarith [round.2]
  · linarith [round.1]

/-- The stored values with an end state other than 0: at most the true ones, with an error that depends only on the
number of second-row vertices. -/
theorem ends_error (start : StartEquations N K) (g : ℕ) :
    (∀ F i, size F ≤ 8 → ¬ Site i → fall g i ≠ 0 →
      0 ≤ unit * D N.reader g F i - K.C g F i ∧ unit * D N.reader g F i - K.C g F i ≤ 4 ^ (g + 1)) ∧
    ∀ F i, size F ≤ 8 → Site i → fall g i ≠ 0 →
      0 ≤ unit * H N.reader g F i - K.C g F i ∧ unit * H N.reader g F i - K.C g F i ≤ 5 / 3 * (4 ^ (g + 1) + 1) := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    have first : ∀ F i, size F ≤ 8 → fall g i ≠ 0 → 0 ≤ unit * D N.reader g F i - K.first N g F i ∧
        unit * D N.reader g F i - K.first N g F i ≤ 4 ^ (g + 1) := by
      intro F i hF hi
      cases g with
      | zero =>
        have e : (K.first N 0 F i : ℝ) = unit * D N.reader 0 F i := by
          by_cases h : F = .nil
          · subst h
            rw [D_zero_nil, ← close_eq]
            simp [Columns.first]
          · rw [D_zero_of_ne _ h]
            simp [Columns.first, h]
        rw [e, sub_self]
        exact ⟨le_rfl, by positivity⟩
      | succ g =>
        exact first_error start (fun a ha => (ih a (by omega)).1) (fun a ha => (ih a (by omega)).2) hF hi
    refine ⟨fun F i hF hs hi => ?_, fun F i hF hs hi => ?_⟩
    · rw [start.C_odd g F i hF hs hi]
      exact first F i hF hi
    · induction F using join_induction with
      | nil =>
        rw [start.C_nil g i hs hi, H_nil]
        have := first .nil i hF hi
        have p : (1 : ℝ) ≤ 4 ^ (g + 1) := one_le_pow₀ (by norm_num)
        exact ⟨this.1, by linarith [this.2]⟩
      | node A B rec =>
        have small : size (A.join B) ≤ 8 := by rw [size_join]; simp only [size] at hF; omega
        have x := rec small
        have y := first (.node A B) i hF hi
        have round := div_table_bounds (K.C g (A.join B) i * N.α)
        have e : ((K.C g (A.join B) i * N.α : ℕ) : ℝ) / 2 ^ 26 = N.reader.α * K.C g (A.join B) i := by
          rw [N.α_eq, Nat.cast_mul]
          ring
        rw [e] at round
        have a0 := N.reader.α_pos.le
        have a1 := N.α_bounds.2
        have low := mul_nonneg a0 x.1
        have high := mul_le_mul a1 x.2 x.1 (by norm_num)
        rw [start.C_node g A B i hF hs hi, H_node, Nat.cast_add]
        constructor
        · linarith [round.2, y.1]
        · linarith [round.1, y.2]

/-! ## The column with the end state 0 -/

/-- The equation of this column, if the errors on the right side are known. `M` bounds the errors of the first descents
that start with a second-row vertex, `Y` those at the sites. -/
theorem zero_step (start : StartEquations N K) {F : Domino.Forest} (hF : size F ≤ 8) {M Y : ℝ} (hM : 0 ≤ M)
    (odd : ∀ j ≤ trees F, ∀ i, ¬ Site i →
      |unit * restD N.reader (front j F) i - K.c (front j F) i| ≤ M * (1 / 2) ^ size (rear j F))
    (even : ∀ j ≤ trees F, ∀ i, Site i → |unit * rest N.reader (rear j F) i - K.c (rear j F) i| ≤ Y) (i : Mask) :
    |unit * restD N.reader F i - K.firstZero N F i| ≤ 2 + 0.52 * (3 / 2 * 87380 + 3 / 4 * M + 0.61 * Y) := by
  have u0 := unit_pos
  have Y0 : 0 ≤ Y := (abs_nonneg _).trans (even 0 (Nat.zero_le _) 0 site_zero)
  let k := up i
  let P : ℕ → ℝ := fun j => (∑ a ∈ range 8, if fall a k = 0 then 0 else
    (K.C a (front j F) k * K.c (rear j F) (fall a k) : ℝ)) + K.c (front j F) k * K.c (rear j F) 0
  let T : ℕ → ℝ := fun j => (∑ a ∈ range 8, if fall a k = 0 then 0 else
    D N.reader a (front j F) k * rest N.reader (rear j F) (fall a k)) +
    restD N.reader (front j F) k * rest N.reader (rear j F) 0
  let S : ℕ := ((cuts F).map fun p =>
    nearNat (fun a => K.C a p.1 k) (K.c p.2) k + K.c p.1 k * K.c p.2 0).sum
  have eS : (S : ℝ) = ∑ j ∈ range (trees F + 1), P j := by
    simp only [S, P, sum_cuts, nearNat]
    push_cast
    rfl
  have eD : restD N.reader F i = (if F = .nil ∧ down i = 0 then N.reader.s * (1 - N.reader.q i) else 0) +
      N.reader.q i * ∑ j ∈ range (trees F + 1), T j := by
    rw [rest_equation, sum_cuts]
    rfl
  -- the values at the sites are small
  have site : ∀ j i, Site i → (K.c (rear j F) i : ℝ) ≤ unit / 2 * (2 / 3) ^ size (rear j F) := by
    intro j i hi
    have h : (K.c (rear j F) i : ℝ) * 3 ^ size (rear j F) ≤ 2 ^ 59 * 2 ^ size (rear j F) := by
      exact_mod_cast start.c_site (rear j F) i ((size_rear_le j F).trans hF) hi
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_)
    norm_num [unit]
  have ends : ∑ a ∈ range 8, (4 : ℝ) ^ (a + 1) = 87380 := by norm_num [sum_range_succ]
  -- one cut
  have one : ∀ j ∈ range (trees F + 1), |unit * unit * T j - P j| ≤ 87380 * (unit / 2) * (2 / 3) ^ size (rear j F) +
      M * (unit / 2) * (1 / 3) ^ size (rear j F) + unit * Y * ∑' g, D N.reader g (front j F) k := by
    intro j hj
    have hj : j ≤ trees F := by have := mem_range.1 hj; omega
    have s1 := (size_front_le j F).trans hF
    let c := unit / 2 * (2 / 3 : ℝ) ^ size (rear j F)
    have c0 : 0 ≤ c := by positivity
    have small : ∀ i, Site i → (K.c (rear j F) i : ℝ) ≤ c := site j
    have near : ∀ a ∈ range 8, |unit * unit * (if fall a k = 0 then 0 else
        D N.reader a (front j F) k * rest N.reader (rear j F) (fall a k)) - (if fall a k = 0 then 0 else
        (K.C a (front j F) k * K.c (rear j F) (fall a k) : ℝ))| ≤
        4 ^ (a + 1) * c + unit * Y * (if fall a k = 0 then 0 else D N.reader a (front j F) k) := by
      intro a _
      by_cases h : fall a k = 0
      · simp only [h, ite_true, mul_zero, sub_zero, abs_zero, add_zero]
        positivity
      · simp only [h, ite_false]
        have x := (ends_error start a).1 (front j F) k s1 (not_site_up i) h
        have y := even j hj (fall a k) (site_fall a k)
        have d0 := D_nonneg N.reader a (front j F) k
        have z := product_error (mul_nonneg u0.le d0) (Nat.cast_nonneg _) ((abs_of_nonneg x.1).le.trans x.2) y
        have a2 := mul_le_mul_of_nonneg_left (small _ (site_fall a k)) (show (0 : ℝ) ≤ 4 ^ (a + 1) by positivity)
        rw [show unit * unit * (D N.reader a (front j F) k * rest N.reader (rear j F) (fall a k)) =
          unit * D N.reader a (front j F) k * (unit * rest N.reader (rear j F) (fall a k)) by ring]
        linarith
    have last : |unit * unit * (restD N.reader (front j F) k * rest N.reader (rear j F) 0) -
        K.c (front j F) k * K.c (rear j F) 0| ≤
        M * (1 / 2) ^ size (rear j F) * c + unit * Y * restD N.reader (front j F) k := by
      have x := odd j hj k (not_site_up i)
      have y := even j hj 0 site_zero
      have d0 := restD_nonneg N.reader (front j F) k
      have z := product_error (mul_nonneg u0.le d0) (Nat.cast_nonneg _) x y
      have a2 := mul_le_mul_of_nonneg_left (small _ site_zero)
        (show (0 : ℝ) ≤ M * (1 / 2) ^ size (rear j F) by positivity)
      rw [show unit * unit * (restD N.reader (front j F) k * rest N.reader (rear j F) 0) =
        unit * restD N.reader (front j F) k * (unit * rest N.reader (rear j F) 0) by ring]
      linarith
    have split := row_split (summable_D N.reader (front j F) k) k
    have e : unit * unit * T j - P j = (∑ a ∈ range 8, (unit * unit * (if fall a k = 0 then 0 else
        D N.reader a (front j F) k * rest N.reader (rear j F) (fall a k)) - (if fall a k = 0 then 0 else
        (K.C a (front j F) k * K.c (rear j F) (fall a k) : ℝ)))) +
        (unit * unit * (restD N.reader (front j F) k * rest N.reader (rear j F) 0) -
          K.c (front j F) k * K.c (rear j F) 0) := by
      simp only [T, P, sum_sub_distrib, ← mul_sum]
      ring
    have power : (1 / 2 : ℝ) ^ size (rear j F) * (2 / 3) ^ size (rear j F) = (1 / 3) ^ size (rear j F) := by
      rw [← mul_pow]
      norm_num
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum near)) last).trans
      (le_of_eq ?_))
    rw [sum_add_distrib, ← sum_mul, ends, ← mul_sum, ← split, ← power]
    simp only [c, restD]
    ring
  -- all cuts
  let V : ℝ := ∑ j ∈ range (trees F + 1), T j
  have all : |unit * unit * V - S| ≤ unit * (3 / 2 * 87380 + 3 / 4 * M + 0.61 * Y) := by
    have mass := mass_firsts N.reader F k
    have s1 : N.reader.s ≤ 0.61 := by linarith [N.s_add, N.α_bounds.1]
    have g1 := sum_pow_rear (c := 2 / 3) (B := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) F
    have g2 := sum_pow_rear (c := 1 / 3) (B := 3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) F
    have e : unit * unit * V - S = ∑ j ∈ range (trees F + 1), (unit * unit * T j - P j) := by
      rw [eS, sum_sub_distrib, mul_sum]
    rw [e]
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum one)).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have a1 := mul_le_mul_of_nonneg_left g1 (show (0 : ℝ) ≤ 87380 * (unit / 2) by positivity)
    have a2 := mul_le_mul_of_nonneg_left g2 (show (0 : ℝ) ≤ M * (unit / 2) by positivity)
    have a3 := mul_le_mul_of_nonneg_left (mass.trans s1) (show (0 : ℝ) ≤ unit * Y by positivity)
    linarith
  have round := times_q (N := N) S i
  have q0 := (N.reader.q_pos i).le
  have q1 := N.q_bound i
  have near : |unit * V - S / unit| ≤ 3 / 2 * 87380 + 3 / 4 * M + 0.61 * Y := by
    have e : unit * V - S / unit = (unit * unit * V - S) / unit := by field_simp
    rw [e, abs_div, abs_of_pos u0, div_le_iff₀ u0]
    linarith
  have scaled := mul_le_mul q1 near (abs_nonneg _) (by norm_num)
  have wide : (0 : ℝ) ≤ N.reader.q i * |unit * V - S / unit| := by positivity
  have eF : (K.firstZero N F i : ℝ) = ((S / 2 ^ 60 * N.q i / 2 ^ 26 : ℕ) : ℝ) +
      unit * (if F = .nil ∧ down i = 0 then N.reader.s * (1 - N.reader.q i) else 0) := by
    change (((S / 2 ^ 60 * N.q i / 2 ^ 26 + if F = .nil ∧ down i = 0 then N.close i else 0 : ℕ)) : ℝ) = _
    split
    · rw [Nat.cast_add, close_eq]
    · simp
  have e : unit * restD N.reader F i - K.firstZero N F i =
      (N.reader.q i * (S / unit) - ((S / 2 ^ 60 * N.q i / 2 ^ 26 : ℕ) : ℝ)) +
        N.reader.q i * (unit * V - S / unit) := by
    rw [eD, eF]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_le]
    constructor <;> linarith [round.1, round.2]
  · rw [abs_mul, abs_of_nonneg q0]
    exact scaled

/-- The errors of the column with the end state 0, by the size of the forest. The equation has the unknown on both
sides, so the proof takes the state with the largest error. -/
theorem zero_error (start : StartEquations N K) (m : ℕ) : ∀ F, size F = m → size F ≤ 8 →
    (∀ i, |unit * restD N.reader F i - K.firstZero N F i| ≤ 350000 * 2 ^ m) ∧
    ∀ i, Site i → |unit * rest N.reader F i - K.c F i| ≤ 440000 * 2 ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro F hm hF
    obtain ⟨top, le_top⟩ := Finite.exists_max fun i => |unit * restD N.reader F i - K.firstZero N F i|
    let M := max (350000 * 2 ^ m) |unit * restD N.reader F top - K.firstZero N F top|
    have p : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have low : (350000 : ℝ) * 2 ^ m ≤ M := le_max_left _ _
    have all : ∀ i, |unit * restD N.reader F i - K.firstZero N F i| ≤ M := fun i => (le_top i).trans (le_max_right _ _)
    -- the sites
    have sites : ∀ i, Site i → |unit * rest N.reader F i - K.c F i| ≤ 0.4 * 440000 / 2 * 2 ^ m + 1 + M := by
      intro i hi
      obtain h | ⟨A, B, rfl⟩ : F = .nil ∨ ∃ A B, F = .node A B := by cases F <;> simp
      · subst h
        rw [start.c_nil i hi, (rest_step N.reader).1 i]
        exact (all i).trans (by linarith)
      · have small : size (A.join B) + 1 = m := by rw [size_join, ← hm]; rfl
        have x := (ih (size (A.join B)) (by omega) (A.join B) rfl (by omega)).2 i hi
        have round := div_table_bounds (K.c (A.join B) i * N.α)
        have e : ((K.c (A.join B) i * N.α : ℕ) : ℝ) / 2 ^ 26 = N.reader.α * K.c (A.join B) i := by
          rw [N.α_eq, Nat.cast_mul]
          ring
        rw [e] at round
        have half : (440000 : ℝ) * 2 ^ size (A.join B) = 440000 / 2 * 2 ^ m := by
          rw [← small, pow_succ]
          ring
        rw [half] at x
        have scaled := mul_le_mul N.α_bounds.2 x (abs_nonneg _) (by norm_num)
        rw [start.c_node A B i hF hi, (rest_step N.reader).2 A B i, Nat.cast_add]
        have e : unit * (N.reader.α * rest N.reader (A.join B) i + restD N.reader (.node A B) i) -
            (((K.c (A.join B) i * N.α / 2 ^ 26 : ℕ) : ℝ) + K.firstZero N (.node A B) i) =
            N.reader.α * (unit * rest N.reader (A.join B) i - K.c (A.join B) i) +
            (N.reader.α * K.c (A.join B) i - ((K.c (A.join B) i * N.α / 2 ^ 26 : ℕ) : ℝ)) +
            (unit * restD N.reader (.node A B) i - K.firstZero N (.node A B) i) := by ring
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (all i))
        · rw [abs_mul, abs_of_pos N.reader.α_pos]
          linarith
        · rw [abs_le]
          constructor <;> linarith [round.1, round.2]
    -- the errors on the right side of the equation
    have odd : ∀ j ≤ trees F, ∀ i, ¬ Site i →
        |unit * restD N.reader (front j F) i - K.c (front j F) i| ≤ M * (1 / 2) ^ size (rear j F) := by
      intro j _ i hi
      have total := size_front_rear j F
      rw [start.c_odd _ i (by omega) hi]
      obtain h | h := Nat.eq_zero_or_pos (size (rear j F))
      · have e := join_front_rear j F
        rw [size_eq_zero.1 h, Domino.Forest.join_nil] at e
        rw [h, e, pow_zero, mul_one]
        exact all i
      · have x := (ih (size (front j F)) (by omega) (front j F) rfl (by omega)).1 i
        refine x.trans ?_
        have e : (2 : ℝ) ^ m * (1 / 2) ^ size (rear j F) = 2 ^ size (front j F) := by
          rw [← hm, ← total, pow_add, mul_assoc, ← mul_pow]
          norm_num
        rw [← e, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right low (by positivity)
    have even : ∀ j ≤ trees F, ∀ i, Site i →
        |unit * rest N.reader (rear j F) i - K.c (rear j F) i| ≤ 1.26 * M := by
      intro j _ i hi
      have total := size_front_rear j F
      obtain h | h := Nat.eq_zero_or_pos (size (front j F))
      · have e := join_front_rear j F
        rw [size_eq_zero.1 h] at e
        have e : rear j F = F := e
        rw [e]
        exact (sites i hi).trans (by linarith)
      · have x := (ih (size (rear j F)) (by omega) (rear j F) rfl (by omega)).2 i hi
        have grow : (2 : ℝ) ^ size (rear j F) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        have half : (2 : ℝ) * 2 ^ size (rear j F) ≤ 2 ^ m := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        exact x.trans (by linarith)
    have step := zero_step start hF (by linarith) odd even top
    have done : M ≤ 350000 * 2 ^ m := by
      refine max_le le_rfl ?_
      by_contra big
      have eM : M = |unit * restD N.reader F top - K.firstZero N F top| := max_eq_right (not_le.1 big).le
      rw [← eM] at step big
      linarith
    exact ⟨fun i => (all i).trans done, fun i hi => (sites i hi).trans (by linarith)⟩

/-! ## A row applied to a function -/

/-- A row applied to a function with a bound at the sites. -/
theorem descend_mul_le (I : Domino.Forest) {f : Mask → ℕ} {b : ℕ} (hf : ∀ j, Site j → f j ≤ b) (i : Mask) :
    K.descend I f i ≤ b * K.descend I (fun _ => 1) i := by
  simp only [Columns.descend, nearNat, mul_add, mul_sum, mul_one]
  refine add_le_add (sum_le_sum fun g _ => ?_) ?_
  · split
    · exact Nat.zero_le _
    · rw [Nat.mul_comm b]
      exact Nat.mul_le_mul_left _ (hf _ (site_fall g i))
  · rw [Nat.mul_comm b]
    exact Nat.mul_le_mul_left _ (hf _ site_zero)

/-- A row for the empty forest applied to a function with a bound at the sites. -/
theorem descend_le (row : ∀ i, Site i → K.descend .nil (fun _ => 1) i ≤ 2 ^ 60) {f : Mask → ℕ} {b : ℕ}
    (hf : ∀ j, Site j → f j ≤ b) {i : Mask} (hi : Site i) : K.descend .nil f i / 2 ^ 60 ≤ b :=
  Nat.div_le_of_le_mul (((descend_mul_le .nil hf i).trans (Nat.mul_le_mul_left b (row i hi))).trans
    (Nat.mul_comm _ _).le)

theorem power_le (row : ∀ i, Site i → K.descend .nil (fun _ => 1) i ≤ 2 ^ 60) {n : ℕ} {F : Domino.Forest}
    (hY : ∀ i, Site i → K.Y n F i ≤ 2 ^ 60) (j : ℕ) : ∀ i, Site i → K.power n F j i ≤ 2 ^ 60 := by
  induction j with
  | zero => exact hY
  | succ j ih => exact fun i hi => descend_le row ih hi

theorem chance_le (row : ∀ i, Site i → K.descend .nil (fun _ => 1) i ≤ 2 ^ 60) (j : ℕ) :
    ∀ i, Site i → K.chance j i ≤ 2 ^ 60 + j := by
  induction j with
  | zero => exact fun i _ => le_rfl
  | succ j ih => exact fun i hi => Nat.succ_le_succ (descend_le row ih hi)

/-- A row of first descents, applied to a function that is known up to an error `e` at the sites. -/
theorem descend_error (start : StartEquations N K) {I : Domino.Forest} (hI : size I ≤ 8) {i : Mask} (hi : Site i)
    {f : Mask → ℕ} {f' : Mask → ℝ} {m e : ℝ} (hm : ∀ j, Site j → (f j : ℝ) ≤ m * unit)
    (he : ∀ j, Site j → |unit * f' j - f j| ≤ e) :
    |unit * drop N.reader I f' i - ((K.descend I f i / 2 ^ 60 : ℕ) : ℝ)| ≤
      1 + m * (600000 * 2 ^ size I) + e * ∑' g, H N.reader g I i := by
  have u0 := unit_pos
  have m0 : 0 ≤ m := by
    have h := (Nat.cast_nonneg (f 0)).trans (hm 0 site_zero)
    exact nonneg_of_mul_nonneg_left h u0
  have near : ∀ a ∈ range 8, |unit * unit * (if fall a i = 0 then 0 else H N.reader a I i * f' (fall a i)) -
      (if fall a i = 0 then 0 else (K.C a I i * f (fall a i) : ℝ))| ≤
      5 / 3 * (4 ^ (a + 1) + 1) * (m * unit) + unit * e * (if fall a i = 0 then 0 else H N.reader a I i) := by
    intro a _
    by_cases h : fall a i = 0
    · simp only [h, ite_true, mul_zero, sub_zero, abs_zero, add_zero]
      positivity
    · simp only [h, ite_false]
      have x := (ends_error start a).2 I i hI hi h
      have y := he (fall a i) (site_fall a i)
      have d0 := H_nonneg N.reader a I i
      have z := product_error (mul_nonneg u0.le d0) (Nat.cast_nonneg _) ((abs_of_nonneg x.1).le.trans x.2) y
      have a2 := mul_le_mul_of_nonneg_left (hm _ (site_fall a i))
        (show (0 : ℝ) ≤ 5 / 3 * (4 ^ (a + 1) + 1) by positivity)
      rw [show unit * unit * (H N.reader a I i * f' (fall a i)) =
        unit * H N.reader a I i * (unit * f' (fall a i)) by ring]
      linarith
  have last : |unit * unit * (rest N.reader I i * f' 0) - K.c I i * f 0| ≤
      440000 * 2 ^ size I * (m * unit) + unit * e * rest N.reader I i := by
    have x := (zero_error start _ I rfl hI).2 i hi
    have y := he 0 site_zero
    have d0 := rest_nonneg N.reader I i
    have z := product_error (mul_nonneg u0.le d0) (Nat.cast_nonneg _) x y
    have a2 := mul_le_mul_of_nonneg_left (hm _ site_zero) (show (0 : ℝ) ≤ 440000 * 2 ^ size I by positivity)
    rw [show unit * unit * (rest N.reader I i * f' 0) = unit * rest N.reader I i * (unit * f' 0) by ring]
    linarith
  have ends : ∑ a ∈ range 8, (5 : ℝ) / 3 * (4 ^ (a + 1) + 1) ≤ 160000 := by norm_num [sum_range_succ]
  have p : (1 : ℝ) ≤ 2 ^ size I := one_le_pow₀ (by norm_num)
  have eD : (K.descend I f i : ℝ) = (∑ a ∈ range 8, if fall a i = 0 then 0 else
      (K.C a I i * f (fall a i) : ℝ)) + K.c I i * f 0 := by
    simp only [Columns.descend, nearNat]
    push_cast
    rfl
  have all : |unit * unit * drop N.reader I f' i - K.descend I f i| ≤
      unit * (m * (600000 * 2 ^ size I) + e * ∑' g, H N.reader g I i) := by
    have e1 : unit * unit * drop N.reader I f' i - K.descend I f i =
        (∑ a ∈ range 8, (unit * unit * (if fall a i = 0 then 0 else H N.reader a I i * f' (fall a i)) -
          (if fall a i = 0 then 0 else (K.C a I i * f (fall a i) : ℝ)))) +
        (unit * unit * (rest N.reader I i * f' 0) - K.c I i * f 0) := by
      rw [drop_split, eD, sum_sub_distrib, ← mul_sum]
      simp only [Growth1324.Upper.near]
      ring
    have split := row_split (summable_H N.reader I i) i
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum near)) last).trans ?_)
    rw [sum_add_distrib, ← sum_mul, ← mul_sum _ _ (unit * e), ← split]
    have mu : 0 ≤ m * unit := by positivity
    have a1 := mul_le_mul_of_nonneg_right ends mu
    have a2 := mul_le_mul_of_nonneg_right p mu
    have e2 : rest N.reader I i = ∑' g, if fall g i = 0 then H N.reader g I i else 0 := rfl
    rw [e2]
    linarith
  have round := div_unit_bounds (K.descend I f i)
  have near : |unit * drop N.reader I f' i - K.descend I f i / unit| ≤
      m * (600000 * 2 ^ size I) + e * ∑' g, H N.reader g I i := by
    have e : unit * drop N.reader I f' i - K.descend I f i / unit =
        (unit * unit * drop N.reader I f' i - K.descend I f i) / unit := by field_simp
    rw [e, abs_div, abs_of_pos u0, div_le_iff₀ u0]
    linarith
  rw [abs_le] at near ⊢
  constructor <;> linarith [near.1, near.2, round.1, round.2]

end Gaps

end Growth1324.Upper
