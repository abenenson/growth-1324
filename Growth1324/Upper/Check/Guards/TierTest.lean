import Growth1324.Upper.Rounding.Dyadic.SlackBound
import Growth1324.Upper.Rounding.Dual.RowBound
import Growth1324.Upper.Check.Guards.PaymentTest

open Folded Folded.Order Folded.Order.Arithmetic Signed
namespace Assembly

abbrev Col (k : ℕ) := Fin 8 × Fin k
abbrev Lane (r k : ℕ) := Fin r ⊕ Col k

/-- Each tier carries its own ordered arithmetic, while both use the same book and tree. -/
structure Tier (n : ℕ) where
  k : ℕ
  r : ℕ
  m : ℕ
  l : ℕ
  pick : Fin k ↪ Fin 26
  idx : Fin m ≃ Lane r k
  pack : Plan
  A : Table (Col k) (Col k)
  H : Table (Fin r) (Col k)
  Z : Table (Fin r) (Col k)
  a : Col k → ℤ
  dual : Col k → ℤ
  z : ℕ
  X : Reserve n → Lane r k → ℤ
  R : Lane r k → Reserve n → Slice
  S : Lane r k → Reserve n → Boundary
  word : Fin n → ℕ
  t : ℕ
  w : ℕ
  c : Table (Fin 8) (Fin 26)
  rows : Reserve n → BudgetRow
  extra : Reserve n → Fin l → ℚ
  major : Reserve n → Fin l → ℚ

variable {n : ℕ} (e : Contour.Site ≃ Fin n) (q : ExactGap.Weights)
  (b : PayCheck.Book n) (B : Book) (tree : Tree) (D : Tier n)

def commonOK := alignedBook B tree (ExactGap.bias q) &&
  decide (∀ i : Fin n, ∀ j : Fin 26, b.φ i j =
    (literal e (Function.Embedding.refl _) B i j : ℤ) - 2^42)

def packedOK :=
  decide (inputs8OK D.pack B tree = true ∧ positiveOK D.a D.dual = true ∧
    Fintype.card (Fin D.r) + 8 * Fintype.card (Fin D.k) ≤ 174 ∧
    (∀ k, check8 D.pack e D.pick B tree D.A (weightedTable D.H D.Z D.dual D.z back8)
      (30+D.z) k (D.idx.symm k).val (D.R k) (D.S k) D.word (fun i => D.X i k) = true) ∧
    (∀ i, placement D.idx D.pack (fun k => D.S k i) (D.rows i) = true) ∧
    gate8 D.idx D.pack e B tree D.t D.w D.c D.X D.word D.rows = true)

noncomputable def V (i : Reserve n) := potential e B D.t (D.c i.1) i.2

noncomputable def kernel := Scan.B e (ExactGap.bias q)

def Ready : Prop :=
  Guard (decode 40 D.a) (decode 40 D.dual) ∧
  (∀ i, 0 ≤ slack ExactGap.alpha (kernel e q) (V e B D) i) ∧
  (∀ i, energy (folded ExactGap.alpha (kernel e q) (slots (features e D.pick B))
    (matrix 40 D.A) (W (reserve 8 (Fin D.k)) (matrix 40 D.H) (decode 40 D.dual)
      (matrix D.z D.Z)) i) ≤ slack ExactGap.alpha (kernel e q) (V e B D) i ^ 2)

theorem sameAlpha : ExactGap.alpha = Folded.Error.alpha := by
  norm_num [ExactGap.alpha, ExactGap.A, ExactGap.Q, Folded.Error.alpha]

theorem ready (hc : commonOK e q b B tree = true) (hp : packedOK e B tree D = true) :
    Ready e q B D := by
  unfold packedOK at hp
  obtain ⟨room,pos,dim,ops,place,gate⟩ := of_decide_eq_true hp
  have shared := (Bool.and_eq_true_iff.mp hc).1
  obtain ⟨_,h,_,bounds⟩ := packed_tier D.pack e D.pick shared D.idx room D.A D.H D.Z
    D.a D.dual D.z pos dim D.X D.R D.S D.word ops D.t D.w D.c D.rows place gate
  unfold Ready
  rw [sameAlpha]
  refine ⟨positive pos,fun i => (bounds i).2.2.2.2.2.le,?_⟩
  intro i
  obtain ⟨_,_,_,size,low,_⟩ := bounds i
  rw [← length_sq, ← Folded.fold]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (size.trans low) 2

end Assembly
