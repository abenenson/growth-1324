module

public import Tests.Paper.Coefficients

@[expose] public section

/-! # The lower bound, rational lower values for the coefficients

This file proves the lemma that turns the two tests (T1) and (T2) on rational numbers into lower bounds for Z(A,D) and
E(A_e,D). -/

open Growth1324.Lower TreeGaps RoundedParents Finset

namespace PaperLower
noncomputable section

/-! ## Definitions -/

/-- The pairs of forests with |A|, |D| ≤ m-1 and |A|+|D| ≤ 8. -/
def InRange (m : ℕ) (A D : Forest) : Prop := size A ≤ m - 1 ∧ size D ≤ m - 1 ∧ size A + size D ≤ 8

/-- The number formed from given values Z and E in the same way as B_e(A,D) from the sums Z and E. -/
def lowB (p : ℚ) (Z : Forest → Forest → ℚ) (E : Forest × Forest → Forest → ℚ) (A D : Forest) (e : ℕ) : ℚ :=
  ∑ r ∈ (terms_finite (cutAt A e) D).toFinset, p ^ 2 * (Z r.A r.D * E r.P r.R)

/-! ## The lemma -/

theorem low_div {v a k n N : ℝ} (hv : 0 ≤ v) (ak : a ≤ k) (hk : 0 < 1 - k) (h : (1 - a) * v ≤ n)
    (hn : n ≤ N) : v ≤ N / (1 - k) := by
  rw [le_div_iff₀ hk]
  linarith [mul_le_mul_of_nonneg_left ak hv]

/-- The lemma on rational lower values. Let 1/4 ≤ p < 1/2 and c be rational, and let Z(A,D) and E(A_e,D) be rational
numbers that are nonnegative for |A|, |D| ≤ m-1, |A|+|D| ≤ 8 and 0 ≤ e ≤ t(A). Suppose:
(T1) c ≥ 0, 1-2p²c ≥ 0, 1-4p² ≤ (1-2p²c)² and Z(∅,∅) = E((∅,∅),∅) = c.
(T2) For all these (A,D) other than (∅,∅), (1-2p²c) Z(A,D) is at most the sum of the B_e(A,D) that are formed from the
given numbers, and (1-p²c) E(A_e,D) ≤ B_e(A,D) + [e = t(A)] p²c Z(A,D) for 0 ≤ e ≤ t(A).
Then the given numbers are at most the sums Z(A,D) and E(A_e,D), for all these A, D and e. -/
theorem lemma_lowvalues (m : ℕ) {p c : ℚ} (lo : 1 / 4 ≤ p) (hi : p < 1 / 2)
    (Z : Forest → Forest → ℚ) (E : Forest × Forest → Forest → ℚ)
    (nonneg : ∀ A D, InRange m A D → 0 ≤ Z A D ∧ ∀ e ≤ A.length, 0 ≤ E (cutAt A e) D)
    (T1 : (0 ≤ c ∧ 0 ≤ 1 - 2 * p ^ 2 * c ∧ 1 - 4 * p ^ 2 ≤ (1 - 2 * p ^ 2 * c) ^ 2) ∧
      Z [] [] = c ∧ E ([],[]) [] = c)
    (T2 : ∀ A D, InRange m A D → ¬ (A = [] ∧ D = []) →
      (1 - 2 * p ^ 2 * c) * Z A D ≤ ∑ e ∈ range (A.length + 1), lowB p Z E A D e ∧
      ∀ e ≤ A.length, (1 - p ^ 2 * c) * E (cutAt A e) D ≤
        lowB p Z E A D e + if e = A.length then p ^ 2 * c * Z A D else 0) :
    ∀ A D, InRange m A D → (Z A D : ℝ) ≤ sumZ p A D ∧
      ∀ e ≤ A.length, (E (cutAt A e) D : ℝ) ≤ sumE p (cutAt A e) D := by
  have lo' : 1 / 4 ≤ (p : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr lo
    push_cast at h
    exact h
  have hi' : (p : ℝ) < 1 / 2 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hi
    push_cast at h
    exact h
  obtain ⟨test,startZ,startE⟩ := T1
  obtain ⟨_,⟨same,value,_⟩,⟨denZ,denE⟩,equations⟩ := proposition_coeff lo' hi'
  have root := ((TreeCoefficients.rootCheck_iff (r := p) (c := c) lo').mp (decide_eq_true test)).2
  have ck : (c : ℝ) ≤ sumZ p [] [] := root.trans_eq value.symm
  generalize start : sumZ (p : ℝ) [] [] = κ at same value denZ denE equations ck
  have pck : (p : ℝ) ^ 2 * c ≤ (p : ℝ) ^ 2 * κ := mul_le_mul_of_nonneg_left ck (sq_nonneg _)
  have pc : 0 ≤ (p : ℝ) ^ 2 * c := mul_nonneg (sq_nonneg _) (by exact_mod_cast test.1)
  suffices all : ∀ n A D, size A + size D = n → InRange m A D → (Z A D : ℝ) ≤ sumZ p A D ∧
      ∀ e ≤ A.length, (E (cutAt A e) D : ℝ) ≤ sumE p (cutAt A e) D from fun A D ↦ all _ A D rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A D hn hr
    by_cases empty : A = [] ∧ D = []
    · obtain ⟨rfl,rfl⟩ := empty
      have cut (e : ℕ) : cutAt [] e = ([],[]) := by simp [cutAt]
      refine ⟨?_,fun e _ ↦ ?_⟩
      · rw [startZ,start]
        exact ck
      · rw [cut,startE,same]
        exact ck
    obtain ⟨eqZ,eqE⟩ := equations A D empty
    obtain ⟨testZ,testE⟩ := T2 A D hr empty
    obtain ⟨posZ,posE⟩ := nonneg A D hr
    have low (e : ℕ) (he : e ≤ A.length) : (lowB p Z E A D e : ℝ) ≤ sumB p A D e := by
      have cast : (lowB p Z E A D e : ℝ) = ∑ r ∈ (terms_finite (cutAt A e) D).toFinset,
          (p : ℝ) ^ 2 * ((Z r.A r.D : ℝ) * (E r.P r.R : ℝ)) := by
        rw [lowB,Rat.cast_sum]
        exact sum_congr rfl fun r _ ↦ by push_cast; rfl
      rw [cast]
      refine sum_le_sum fun r mem ↦ ?_
      obtain ⟨⟨less,less'⟩,a,b,d,d'⟩ := (eqE e he).2 r ((terms_finite _ _).mem_toFinset.mp mem)
      obtain ⟨r1,r2,r3⟩ := hr
      have inside : InRange m r.A r.D := ⟨a.trans r1,d.trans r2,by omega⟩
      have inside' : InRange m (r.P.1 ++ r.P.2) r.R := ⟨b.trans r1,d'.trans r2,by omega⟩
      have len : r.P.1.length ≤ (r.P.1 ++ r.P.2).length := by
        rw [List.length_append]
        exact Nat.le_add_right _ _
      have cut : cutAt (r.P.1 ++ r.P.2) r.P.1.length = r.P := by simp [cutAt]
      have z := (ih _ (hn ▸ less) r.A r.D rfl inside).1
      have v := (ih _ (hn ▸ less') (r.P.1 ++ r.P.2) r.R rfl inside').2 _ len
      have v0 := (nonneg _ _ inside').2 _ len
      rw [cut] at v v0
      have z0 : (0 : ℝ) ≤ Z r.A r.D := by exact_mod_cast (nonneg _ _ inside).1
      exact mul_le_mul_of_nonneg_left (mul_le_mul z v (by exact_mod_cast v0) (z0.trans z)) (sq_nonneg _)
    have posZ' : (0 : ℝ) ≤ Z A D := by exact_mod_cast posZ
    have first : (Z A D : ℝ) ≤ sumZ p A D := by
      rw [eqZ]
      have h : (1 - 2 * (p : ℝ) ^ 2 * c) * Z A D ≤ ∑ e ∈ range (A.length + 1), (lowB p Z E A D e : ℝ) := by
        exact_mod_cast testZ
      exact low_div posZ' (by linarith) denZ h
        (sum_le_sum fun e he ↦ low e (Nat.le_of_lt_succ (mem_range.mp he)))
    refine ⟨first,fun e he ↦ ?_⟩
    rw [(eqE e he).1]
    have posE' : (0 : ℝ) ≤ E (cutAt A e) D := by exact_mod_cast posE e he
    have t := testE e he
    by_cases last : e = A.length
    · rw [ite_eq_left last] at t ⊢
      have h : (1 - (p : ℝ) ^ 2 * c) * E (cutAt A e) D ≤ lowB p Z E A D e + (p : ℝ) ^ 2 * c * Z A D := by
        exact_mod_cast t
      exact low_div posE' pck denE h
        (add_le_add (low e he) (mul_le_mul pck first posZ' (pc.trans pck)))
    · rw [ite_eq_right last,add_zero] at t ⊢
      have h : (1 - (p : ℝ) ^ 2 * c) * E (cutAt A e) D ≤ lowB p Z E A D e := by
        exact_mod_cast t
      exact low_div posE' pck denE h (low e he)

end
end PaperLower

/-- info: 'PaperLower.lemma_lowvalues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.lemma_lowvalues
