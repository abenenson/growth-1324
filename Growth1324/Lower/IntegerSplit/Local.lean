module

public import Growth1324.Lower.PositiveCircuit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Local inequalities for the reverse pass. -/
namespace Growth1324.Lower.IntegerSplit
open PositiveCircuit

noncomputable def pot (s z : ℕ) (y : ℝ) := Real.log (y / ((z : ℝ) / s))

def left (p l z : ℕ) := p * l / z

theorem split_bounds {p l r z : ℕ} (hz : 0 < z) (e : z = l + r) :
    left p l z ≤ p ∧ left p l z * z ≤ p * l ∧
      (p - left p l z) * z ≤ (p + z) * r := by
  have hl : left p l z * z ≤ p * l := Nat.div_mul_le_self _ _
  have hb := Nat.le_of_mul_le_mul_right
    (hl.trans (Nat.mul_le_mul_left p (show l ≤ z by omega))) hz
  refine ⟨hb, hl, ?_⟩
  by_cases hr : r = 0
  · subst r
    rw [Nat.add_zero] at e
    subst z
    simp [left, Nat.mul_div_cancel _ hz]
  have rem : p * l % z + left p l z * z = p * l := by
    rw [Nat.mul_comm (left p l z)]
    exact Nat.mod_add_div _ _
  have hrem := (Nat.mod_lt (p * l) hz).le.trans
    (show z ≤ z * r by simpa using Nat.mul_le_mul_left z (show 1 ≤ r by omega))
  have tot : (p - left p l z) * z + left p l z * z = p * l + p * r := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hb, ← Nat.mul_add, ← e]
  rw [Nat.add_mul]
  omega

/-- Compare a child's potential to its parent's. The number c stands for the
rounding of a load. Even a zero-valued child is permitted when k is zero. -/
theorem share {s w z k p c : ℕ} {y t : ℝ} (hs : 0 < s) (hz : 0 < z)
    (ht : 0 < t) (hy : 0 ≤ y) (hyt : y ≤ t) (support : 0 < w → 0 < y)
    (bound : k * z ≤ (p + c) * w) :
    k * (pot s w y - pot s z t) ≤ p * (y / t) + c - k := by
  by_cases hk : k = 0
  · simp only [hk, Nat.cast_zero, zero_mul, sub_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hy ht.le)) (Nat.cast_nonneg _)
  have hw : 0 < w := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at bound
    exact (Nat.mul_pos (Nat.pos_of_ne_zero hk) hz).not_ge bound
  have hY := support hw
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hkw : (k : ℝ) * z / w ≤ p + (c : ℝ) := by
    apply (div_le_iff₀ hw').2
    exact_mod_cast bound
  have hr : 0 < y / (w / (s : ℝ)) := by positivity
  have ht' : 0 < t / (z / (s : ℝ)) := by positivity
  unfold pot
  rw [← Real.log_div hr.ne' ht'.ne']
  calc
    _ ≤ (k : ℝ) * ((y / (w / (s : ℝ))) / (t / (z / (s : ℝ))) - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hr ht')) (Nat.cast_nonneg k)
    _ = ((k : ℝ) * z / w) * (y / t) - k := by field_simp
    _ ≤ ((p : ℝ) + c) * (y / t) - k :=
      sub_le_sub (mul_le_mul_of_nonneg_right hkw (div_nonneg hy ht.le)) le_rfl
    _ ≤ _ := by
      rw [add_mul]
      exact sub_le_sub (add_le_add le_rfl
        (mul_le_of_le_one_right (Nat.cast_nonneg c) ((div_le_one ht).2 hyt))) le_rfl

theorem add_bound (p : ℕ) {s l r z : ℕ} {a b : ℝ} (hs : 0 < s) (hz : 0 < z)
    (e : z = l + r) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < a + b)
    (hl : 0 < l → 0 < a) (hr : 0 < r → 0 < b) :
    left p l z * pot s l a + ((p - left p l z : ℕ) : ℝ) * pot s r b ≤
      p * pot s z (a + b) + z := by
  obtain ⟨hk, h1, h2⟩ := split_bounds (p := p) hz e
  have hA := share (p := p) (c := 0) hs hz ht ha (by linarith) hl
    (show left p l z * z ≤ (p + 0) * l from h1)
  have hB := share (p := p) (c := z) hs hz ht hb (by linarith) hr h2
  have he : (p : ℝ) * (a / (a + b)) + p * (b / (a + b)) = p := by
    rw [← mul_add, ← add_div, div_self ht.ne', mul_one]
  rw [Nat.cast_zero] at hA
  rw [Nat.cast_sub hk] at hB ⊢
  linarith only [hA, hB, he]

theorem mul_support {l r s : ℕ} (h : 0 < l * r / s) : 0 < l ∧ 0 < r := by
  have hp := h.trans_le (Nat.div_le_self _ _)
  constructor
  · by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hp
  · by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hp

theorem mul_bound {s l r z : ℕ} {a b : ℝ} (hs : 0 < s) (hz : 0 < z)
    (e : z = l * r / s) (ha : 0 < a) (hb : 0 < b) :
    pot s l a + pot s r b ≤ pot s z (a * b) := by
  obtain ⟨hl, hr⟩ := mul_support (e ▸ hz : 0 < l * r / s)
  have floor : (z : ℝ) * s ≤ (l : ℝ) * r := by
    exact_mod_cast (show z * s ≤ l * r by rw [e]; exact Nat.div_mul_le_self _ _)
  unfold pot
  have ha' : 0 < a / (l / (s : ℝ)) := by positivity
  have hb' : 0 < b / (r / (s : ℝ)) := by positivity
  rw [← Real.log_mul ha'.ne' hb'.ne', div_mul_div_comm]
  apply Real.log_le_log (by positivity)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [div_mul_div_comm]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right floor (Nat.cast_nonneg _))

theorem lit_floor (q : Fraction) {s z : ℕ} (hs : 0 < s)
    (e : z = s * q.num / (q.predDen + 1)) : (z : ℝ) / s ≤ q.real := by
  simp only [Fraction.real, Fraction.rat, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_add, Rat.cast_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [mul_comm (q.num : ℝ)]
  exact_mod_cast (show z * (q.predDen + 1) ≤ s * q.num by
    rw [e]; exact Nat.div_mul_le_self _ _)

end Growth1324.Lower.IntegerSplit

open Growth1324.Lower.IntegerSplit
