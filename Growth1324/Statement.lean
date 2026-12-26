module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FinCases

/-! # The growth rate of the permutations avoiding 1324: definitions and statement

This file imports only Mathlib. It defines the permutations that avoid the pattern 1324 and
their number `a n`, checks both definitions, and states the proposition `GrowthRate1324`.
The proposition is stated here and not proved here.

Positions and values are the natural numbers less than `n`, numbered from zero. A permutation of `n`
elements is a bijection of `Fin n` with itself.
-/

@[expose] public section

open Filter Topology

namespace Growth1324

/-! ## The definitions -/

/-- The permutation `π` avoids 1324: there are no four positions `i < j < k < l` whose values
satisfy `π i < π k < π j < π l`. The positions need not be adjacent. -/
def Avoids {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ π i < π k ∧ π k < π j ∧ π j < π l

/-- The number of permutations of `n` elements that avoid 1324. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {π : Equiv.Perm (Fin n) // Avoids π}

/-! ## The definition is classical pattern avoidance -/

/-- The permutation `π` contains the pattern `σ`: at some increasing choice of positions, the
values of `π` are in the same relative order as the values of `σ`. -/
def Contains {k n : ℕ} (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ x y : Fin k, σ x < σ y ↔ π (f x) < π (f y)

/-- The permutation written 1324 in one-line notation. Numbered from zero it is 0213, which
exchanges 1 and 2. -/
def pattern1324 : Equiv.Perm (Fin 4) := Equiv.swap 1 2

/-- One-line notation of `pattern1324`, numbered from zero. -/
theorem pattern1324_values :
    pattern1324 0 = 0 ∧ pattern1324 1 = 2 ∧ pattern1324 2 = 1 ∧ pattern1324 3 = 3 := by
  decide

/-- `Avoids` is the negation of classical containment of 1324. -/
theorem avoids_iff_not_contains {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Avoids π ↔ ¬ Contains pattern1324 π := by
  refine not_congr ⟨?_,?_⟩
  · rintro ⟨i,j,k,l,hij,hjk,hkl,hik,hkj,hjl⟩
    have positions : StrictMono ![i,j,k,l] := Fin.strictMono_iff_lt_succ.mpr fun x ↦ by
      fin_cases x
      · exact hij
      · exact hjk
      · exact hkl
    have values : StrictMono ![π i,π k,π j,π l] := Fin.strictMono_iff_lt_succ.mpr fun x ↦ by
      fin_cases x
      · exact hik
      · exact hkj
      · exact hjl
    have read (x : Fin 4) : ![π i,π k,π j,π l] (pattern1324 x) = π (![i,j,k,l] x) := by
      fin_cases x <;> rfl
    refine ⟨OrderEmbedding.ofStrictMono _ positions,fun x y ↦ ?_⟩
    have e := (values.lt_iff_lt (a := pattern1324 x) (b := pattern1324 y)).symm
    rw [read x,read y] at e
    exact e
  · rintro ⟨f,hf⟩
    exact ⟨f 0,f 1,f 2,f 3,f.strictMono (by decide),f.strictMono (by decide),
      f.strictMono (by decide),(hf 0 2).mp (by decide),(hf 2 1).mp (by decide),
      (hf 1 3).mp (by decide)⟩

/-! ## The first six counts -/

instance {n : ℕ} (π : Equiv.Perm (Fin n)) : Decidable (Avoids π) :=
  inferInstanceAs (Decidable (¬ ∃ i j k l : Fin n,
    i < j ∧ j < k ∧ k < l ∧ π i < π k ∧ π k < π j ∧ π j < π l))

/-- The numbers of permutations of 0, 1, 2, 3, 4 and 5 elements that avoid 1324. The value
`a 5 = 103` shows that the four positions need not be adjacent. If they had to be, it would be 110.
These six numbers are the same for every pattern of length 4. That the pattern is 1324 is the
content of `avoids_iff_not_contains`. -/
theorem first_counts :
    a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 6 ∧ a 4 = 23 ∧ a 5 = 103 := by
  simp only [a,Nat.card_eq_fintype_card]
  decide +kernel

/-! ## The statement -/

/-- There is a real number `L` with the following properties.

* The numbers `a n ^ (1 / n)` converge to `L`. This limit is called the growth rate, or
  Stanley–Wilf limit, of the permutations avoiding 1324.
* `11 < L` and `L < 12`.
* The series `∑ a n * t ^ n` converges for `0 < t < 1 / L` and diverges for `t > 1 / L`. So
  `1 / L` is its radius of convergence.

Every fraction is a quotient of real numbers. The power `a n ^ (1 / n)` is a real power, and `t ^ n`
is a natural power. At `n = 0` the exponent `1 / n` is `0` in Mathlib, which does not affect the
limit. `Summable` means that the series converges, to the same sum in every order of the terms. For
`t > 0` the terms are nonnegative, so this is ordinary convergence. -/
def GrowthRate1324 : Prop :=
  ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
    11 < L ∧ L < 12 ∧
    (∀ t : ℝ, 0 < t → t < 1 / L → Summable fun n : ℕ ↦ (a n : ℝ) * t ^ n) ∧
    ∀ t : ℝ, 1 / L < t → ¬ Summable fun n : ℕ ↦ (a n : ℝ) * t ^ n

end Growth1324
