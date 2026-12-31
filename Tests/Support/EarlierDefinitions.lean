module

public import Growth1324.Shared.Count
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FinCases

/-! # The 1324-avoidance sequence, its growth constant and its radius

Every definition here is spelled out over Mathlib. `Growth1324.Shared.Count` is imported only
for the equivalences and positivity in the last section.
-/
@[expose] public section
namespace Unified1324
open Filter Topology

/-! ## The counting sequence -/

/-- No four positions carry the relative order 1324. -/
def Avoids {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → π i < π k → π k < π j → π j < π l → False

/-- The class Av_n(1324). -/
abbrev Av1324 (n : ℕ) := {π : Equiv.Perm (Fin n) // Avoids π}

/-- The number of 1324-avoiding permutations of length n. The empty one counts. -/
noncomputable def av1324Count (n : ℕ) : ℕ := Nat.card (Av1324 n)

/-- The nth root of the count. At length zero the exponent is 1/0 = 0 and the value is 1. -/
noncomputable def av1324Root (n : ℕ) : ℝ := (av1324Count n : ℝ) ^ (1 / (n : ℝ))

/-- The growth constant. It is meaningful once `av1324Root` is known to converge. -/
noncomputable def av1324Limit : ℝ := limUnder atTop av1324Root

/-- The reciprocal of the growth constant. -/
noncomputable def av1324Radius : ℝ := av1324Limit⁻¹

/-- Convergence of the generating function for real `t` with `0 < t < r`. -/
def InsideRadius (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < r → Summable (fun n : ℕ ↦ (av1324Count n : ℝ) * t ^ n)

/-! ## The definition is classical pattern containment -/

/-- Classical containment of σ in π. -/
def Contains {k n : ℕ} (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ a b : Fin k, σ a < σ b ↔ π (f a) < π (f b)

/-- The pattern 1324 has one-line notation 0213 with positions and values numbered from zero. -/
def pattern1324 : Equiv.Perm (Fin 4) := Equiv.swap 1 2

theorem avoids_iff_not_contains {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Avoids π ↔ ¬ Contains pattern1324 π := by
  constructor
  · rintro h ⟨f,hf⟩
    exact h (f 0) (f 1) (f 2) (f 3) (f.strictMono (by decide)) (f.strictMono (by decide))
      (f.strictMono (by decide)) ((hf 0 2).mp (by decide)) ((hf 2 1).mp (by decide))
      ((hf 1 3).mp (by decide))
  · intro h i j k l hij hjk hkl hik hkj hjl
    have positions : StrictMono ![i,j,k,l] := Fin.strictMono_iff_lt_succ.mpr fun a ↦ by
      fin_cases a
      · exact hij
      · exact hjk
      · exact hkl
    have values : StrictMono ![π i,π k,π j,π l] := Fin.strictMono_iff_lt_succ.mpr fun a ↦ by
      fin_cases a
      · exact hik
      · exact hkj
      · exact hjl
    have read (a : Fin 4) : ![π i,π k,π j,π l] (pattern1324 a) = π (![i,j,k,l] a) := by
      fin_cases a <;> rfl
    refine h ⟨OrderEmbedding.ofStrictMono _ positions,fun a b ↦ ?_⟩
    have e := (values.lt_iff_lt (a := pattern1324 a) (b := pattern1324 b)).symm
    rw [read a,read b] at e
    exact e

/-! ## Facts that need only convergence of the roots -/

variable {L : ℝ}

theorem limit_eq_of (h : Tendsto av1324Root atTop (𝓝 L)) : av1324Limit = L := by
  rw [av1324Limit,h.limUnder_eq]

theorem tendsto_limit_of (h : Tendsto av1324Root atTop (𝓝 L)) :
    Tendsto av1324Root atTop (𝓝 av1324Limit) := by
  rw [limit_eq_of h]
  exact h

/-! ## Equivalence with the definitions used in the proofs -/

theorem avoids_shared {n : ℕ} (π : Equiv.Perm (Fin n)) : Avoids π ↔ StanleyWilf.Avoids π :=
  Iff.rfl

def equivShared (n : ℕ) : Av1324 n ≃ StanleyWilf.Av n :=
  Equiv.subtypeEquivRight avoids_shared

theorem count_shared (n : ℕ) : av1324Count n = StanleyWilf.count n :=
  Nat.card_congr (equivShared n)

theorem root_shared : av1324Root = StanleyWilf.root := by
  funext n
  rw [av1324Root,StanleyWilf.root,count_shared]

theorem count_pos (n : ℕ) : 0 < av1324Count n := by
  rw [count_shared]
  exact StanleyWilf.count_pos n

end Unified1324
