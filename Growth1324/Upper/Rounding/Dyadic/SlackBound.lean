import Growth1324.Upper.Rounding.Dyadic.SlackLift

/-! The packed bounds use finite checks, including agreement with the rational bias. -/
namespace Folded.Order.Arithmetic
open Contour Error Signed Finset

variable {m n : ℕ} {L I : Type} [Fintype L]

def Centers (idx : Fin m ≃ L) (P : Plan) (X : I → L → ℤ)
    (S : L → I → Boundary) (rows : I → BudgetRow) : Prop :=
  ∀ i, ∀ j : Fin m, let a := (S (idx j) i).sumWord
    a.lane = j.val ∧ a.stride = 30+P.a ∧ a.fields (2*m-1-j.val) = X i (idx j) ∧
    Packed.squareRead a.stride m a.input (rows i).block.offsets = 2 * ∑ k, X i k ^ 2

theorem actual_centers (idx : Fin m ≃ L) (P : Plan) (X : I → L → ℤ)
    (S : L → I → Boundary) (rows : I → BudgetRow) {w : ℕ} {V : Vec I} {Y U : I → ℤ}
    (pass : Passed idx P V Y U X rows w)
    (place : ∀ i, placement idx P (fun k => S k i) (rows i) = true) :
    Centers idx P X S rows := by
  intro i j
  have loc := place i
  unfold placement at loc
  obtain ⟨lane,stride,_,input,field⟩ := (of_decide_eq_true loc).2 j
  have lay := ((square_iff idx (X i) (rows i).block _).mp (pass i).2).1
  have eq := center idx _ _ lay
  unfold layoutOK at lay
  refine ⟨lane,stride,field.trans ((of_decide_eq_true lay).2.2.1 j).1,?_⟩
  change (S (idx j) i).sumWord.stride = 30+P.a at stride
  change (S (idx j) i).sumWord.input = (rows i).block.input at input
  simp only [stride,input]
  exact eq

variable {K D : Type} [Fintype K] [DecidableEq K] [Fintype D] {B : Book} {tree : Tree}
    {b : Scan.Bias} (P : Plan) (e : Site ≃ Fin n) (pick : K ↪ Fin 26)
    (book : alignedBook B tree b = true)

include book
/-- With an aligned book, passing reserve checks and the dimension bound, the packed centers are exact and the decoded tier satisfies the residual inequality and slack bounds. -/
theorem packed_tier (idx : Fin m ≃ (D ⊕ (Fin 8 × K))) (room : inputs8OK P B tree = true)
    (A : Table (Fin 8 × K) (Fin 8 × K)) (H Z : Table D (Fin 8 × K))
    (a b' : (Fin 8 × K) → ℤ) (z : ℕ) (pos : positiveOK a b' = true)
    (dim : Fintype.card D + 8 * Fintype.card K ≤ 174)
    (X : Reserve n → (D ⊕ (Fin 8 × K)) → ℤ) (R : (D ⊕ (Fin 8 × K)) → Reserve n → Slice)
    (S : (D ⊕ (Fin 8 × K)) → Reserve n → Boundary) (word : Fin n → ℕ)
    (ops : ∀ k, check8 P e pick B tree A (weightedTable H Z b' z back8) (30+z)
      k (idx.symm k).val (R k) (S k) word (fun i => X i k) = true)
    (t w : ℕ) (c : Table (Fin 8) (Fin 26)) (rows : Reserve n → BudgetRow)
    (place : ∀ i, placement idx P (fun k => S k i) (rows i) = true)
    (ok : gate8 idx P e B tree t w c X word rows = true) :
    Centers idx P X S rows ∧ ∃ h : check B tree = true,
      Accepted (reserve 8 K) (matrix 40 H) (matrix z Z) (decode 40 a) (decode 40 b')
        (Scan.B e b) (slots (features e pick B)) (matrix 40 A)
        (fun i => potential e B t (c i.1) i.2) (fun i => amount t (rows i))
        (fun i => out8 P h (2*m) i.1 (Scan.init e i.2)) X := by
  unfold alignedBook at book
  obtain ⟨h,hf,hq⟩ := of_decide_eq_true book
  refine ⟨actual_centers idx P X S rows (rows8 idx P e h ok).2 place,h,?_⟩
  refine slack_tier P e pick h hf hq idx ((room8_iff P h).mp room)
    (matrix 40 A) (matrix 40 H) (matrix z Z) (decode 40 a) (decode 40 b')
    (positive pos) dim X ?_ c rows ok
  intro k
  exact inputs_eight P e pick h (fun i j => decoded 40 (A i j))
    (weighted_exact H Z b' z (reserve 8 K) back8 tails_exact) (ops k)

theorem packed_free (idx : Fin m ≃ (D ⊕ K)) (room : inputs1OK P B tree = true)
    (A : Table K K) (H Z : Table D K)
    (a b' : K → ℤ) (z : ℕ) (pos : positiveOK a b' = true)
    (dim : Fintype.card D + Fintype.card K ≤ 174)
    (X : Fin n → (D ⊕ K) → ℤ) (R : (D ⊕ K) → Fin n → Slice)
    (S : (D ⊕ K) → Fin n → Boundary) (word : Fin n → ℕ)
    (ops : ∀ k, check1 P e pick B tree A (weightedTable H Z b' z ident) (30+z)
      k (idx.symm k).val (R k) (S k) word (fun i => X i k) = true)
    (t w : ℕ) (c : Fin 26 → ℤ) (rows : Fin n → BudgetRow)
    (place : ∀ i, placement idx P (fun k => S k i) (rows i) = true)
    (ok : gate1 idx P e B tree t w c X word rows = true) :
    Centers idx P X S rows ∧ ∃ h : check B tree = true,
      Accepted free (matrix 40 H) (matrix z Z) (decode 40 a) (decode 40 b')
        (Scan.G e b) (features e pick B) (matrix 40 A)
        (potential e B t c) (fun i => amount t (rows i))
        (fun i => out1 P h (2*m) (Scan.init e i)) X := by
  unfold alignedBook at book
  obtain ⟨h,hf,hq⟩ := of_decide_eq_true book
  refine ⟨actual_centers idx P X S rows (rows1 idx P e h ok).2 place,h,?_⟩
  refine slack_free P e pick h hf hq idx ((room1_iff P h).mp room)
    (matrix 40 A) (matrix 40 H) (matrix z Z) (decode 40 a) (decode 40 b')
    (positive pos) dim X ?_ c rows ok
  intro k
  exact inputs_free P e pick h (fun i j => decoded 40 (A i j))
    (weighted_exact H Z b' z free ident ident_exact) (ops k)

end Folded.Order.Arithmetic
