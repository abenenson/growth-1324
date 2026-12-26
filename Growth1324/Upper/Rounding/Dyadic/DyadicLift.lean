import Growth1324.Upper.Rounding.Dyadic.WeightedMatrix

/-! The two ordered lifts with integer matrix data and finite local tests. -/
namespace Folded.Order.Arithmetic
open Contour Error Signed Finset

variable {K D : Type} [Fintype K] [DecidableEq K] [Fintype D] {n : ℕ}
    {B : Book} {tree : Tree} {b : Scan.Bias} (P : Plan) (e : Site ≃ Fin n)
    (pick : K ↪ Fin 26) (h : check B tree = true) (hf : format B tree = true)
    (hq : ∀ s ∈ order tree, b.q s = (B.q s : ℚ) / 2^30)

include hf hq in
theorem integer_tier (room : inputs8OK P B tree = true)
    (A : Table (Fin 8 × K) (Fin 8 × K)) (H Z : Table D (Fin 8 × K))
    (a c : Fin 8 × K → ℤ) (z : ℕ) (V : Vec (Reserve n))
    (pos : positiveOK a c = true) (dim : Fintype.card D + 8 * Fintype.card K ≤ 174)
    (X : Reserve n → D ⊕ (Fin 8 × K) → ℤ)
    (l : D ⊕ (Fin 8 × K) → ℕ) (R : D ⊕ (Fin 8 × K) → Reserve n → Slice)
    (S : D ⊕ (Fin 8 × K) → Reserve n → Boundary) (word : Fin n → ℕ)
    (ops : ∀ k, check8 P e pick B tree A (weightedTable H Z c z back8) (30+z)
      k (l k) (R k) (S k) word (fun i => X i k) = true)
    (Y : Reserve n → ℤ) (ce : ∀ i, Ceiling (V i) (Y i)) (v : ℕ)
    (up : channel8 P e B tree v .up Y = true)
    (test : ∀ i, Test (X i) (rawSlack (Y i) (out8 P h v i.1 (Scan.init e i.2)))) :
    Lift (reserve 8 K) (matrix 40 H) (decode 40 a) alpha (Scan.B e b)
      (slots (features e pick B)) (matrix 40 A) V := by
  refine tier P e pick h hf hq ((room8_iff P h).mp room) (matrix 40 A)
    (matrix 40 H) (matrix z Z) (decode 40 a) (decode 40 c) V
    (positive pos) dim X ?_ Y ce v up test
  intro k
  exact inputs_eight P e pick h (fun i j => decoded 40 (A i j))
    (weighted_exact H Z c z (reserve 8 K) back8 tails_exact) (ops k)

include hf hq in
theorem integer_free (room : inputs1OK P B tree = true)
    (A : Table K K) (H Z : Table D K) (a c : K → ℤ) (z : ℕ) (V : Vec (Fin n))
    (pos : positiveOK a c = true) (dim : Fintype.card D + Fintype.card K ≤ 174)
    (X : Fin n → D ⊕ K → ℤ)
    (l : D ⊕ K → ℕ) (R : D ⊕ K → Fin n → Slice)
    (S : D ⊕ K → Fin n → Boundary) (word : Fin n → ℕ)
    (ops : ∀ k, check1 P e pick B tree A (weightedTable H Z c z ident) (30+z)
      k (l k) (R k) (S k) word (fun i => X i k) = true)
    (Y : Fin n → ℤ) (ce : ∀ i, Ceiling (V i) (Y i)) (v : ℕ)
    (up : channel1 P e B tree v .up Y = true)
    (test : ∀ i, Test (X i) (rawSlack (Y i) (out1 P h v (Scan.init e i)))) :
    Lift free (matrix 40 H) (decode 40 a) alpha (Scan.G e b)
      (features e pick B) (matrix 40 A) V := by
  refine unshifted P e pick h hf hq ((room1_iff P h).mp room) (matrix 40 A)
    (matrix 40 H) (matrix z Z) (decode 40 a) (decode 40 c) V
    (positive pos) dim X ?_ Y ce v up test
  intro k
  exact inputs_free P e pick h (fun i j => decoded 40 (A i j))
    (weighted_exact H Z c z free ident ident_exact) (ops k)

end Folded.Order.Arithmetic
