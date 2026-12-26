import Growth1324.Upper.Rounding.Dyadic.ActiveInputs

/-! Construct both halves of the exact weighted matrix from integer arrays. -/
namespace Folded.Order.Arithmetic
open Finset

variable {J D K : Type}

noncomputable def decode (s : ℕ) (a : J → ℤ) : Vec J := fun j => (a j : ℝ) / 2^s
noncomputable def matrix (s : ℕ) (A : Table D J) : Mat D J := fun d => decode s (A d)

def ident [DecidableEq J] : Table J J := fun i j => if i = j then 1 else 0

def back8 [DecidableEq K] : Table (Fin 8 × K) (Fin 8 × K) :=
  fun i j => if i.2 = j.2 then (if i.1.val ≤ j.1.val then 1 else 0) else 0

theorem ident_exact [DecidableEq J] (i j : J) : Rep 0 (ident i j) (eye i j) := by
  by_cases h : i = j <;> simp [Rep, ident, eye, h]

theorem tails_exact [Fintype K] [DecidableEq K] (i j : Fin 8 × K) :
    Rep 0 (back8 i j) ((reserve 8 K).back i j) := by
  by_cases he : i.2 = j.2 <;> by_cases hl : i.1.val ≤ j.1.val <;>
    simp [Rep, back8, reserve, tails, he, hl]

variable [Fintype J]

def positiveOK (a b : J → ℤ) : Bool :=
  decide (∀ j, 0 < a j ∧ 0 < b j ∧ 2^80 ≤ a j * b j)

theorem positive {a b : J → ℤ} (h : positiveOK a b = true) :
    Guard (decode 40 a) (decode 40 b) := by
  unfold positiveOK at h
  have ok := of_decide_eq_true h
  refine scaled_guard (fun j => (a j : ℝ)) (fun j => (b j : ℝ))
    (s := 2^40) (by norm_num) ?_ ?_ ?_
  · intro j
    exact_mod_cast (ok j).1
  · intro j
    exact_mod_cast (ok j).2.1
  intro j
  rw [← pow_mul]
  exact_mod_cast (ok j).2.2

variable [DecidableEq J] [Fintype D] (H Z : Table D J) (b : J → ℤ) (z : ℕ)

def complement (i j : J) :=
  2^(40+z) * ident i j - ∑ d, H d i * Z d j

def weightedTable (back : Table J J) : Table (D ⊕ J) J :=
  Sum.elim (fun d j => 2^80 * Z d j)
    (fun i j => b i * ∑ u, back i u * complement H Z z u j)

omit [Fintype J] in
theorem complement_exact (i j : J) :
    Rep (40+z) (complement H Z z i j)
      (eye i j - mm (tr (matrix 40 H)) (matrix z Z) i j) := by
  have first := raiseBy (40+z) (ident_exact i j)
  rw [Nat.add_zero] at first
  exact minus first (totalRep fun d => times (decoded 40 (H d i)) (decoded z (Z d j)))

theorem weighted_exact (d : Difference J) (back : Table J J)
    (hb : ∀ i j, Rep 0 (back i j) (d.back i j)) (k : D ⊕ J) (j : J) :
    Rep (50+(30+z)) (weightedTable H Z b z back k j)
      (W d (matrix 40 H) (decode 40 b) (matrix z Z) k j) := by
  cases k with
  | inl k =>
    rw [show 50+(30+z) = 80+z by omega]
    exact raiseBy 80 (decoded z (Z k j))
  | inr i =>
    rw [show 50+(30+z) = 40+(0+(40+z)) by omega]
    exact times (decoded 40 (b i)) (totalRep fun u =>
      times (hb i u) (complement_exact H Z z u j))

end Folded.Order.Arithmetic
