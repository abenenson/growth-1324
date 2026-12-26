module

public import Growth1324.Lower.Finite.Units.Repetition

/-! # The two projections of a reflected column

The outgoing projection reverses the list of units and swaps the
two pieces in each. Independent identical piece laws make this a
measure-preserving involution on the physical columns.
-/
@[expose] public section
namespace Domino.Transport.Batch
open Finset Real Motif Motif.Column Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
noncomputable section

variable {α ι κ δ : Type} {m : ℕ}

def reverseSwap : Row δ m ≃ Row δ m where
  toFun v i := (v i.rev).swap
  invFun v i := (v i.rev).swap
  left_inv v := funext fun _ ↦ by simp
  right_inv v := funext fun _ ↦ by simp

theorem reversed (v : Row δ m) : flipSide (List.ofFn v) = List.ofFn (reverseSwap v) := by
  apply List.ext_getElem
  · simp [flipSide]
  intro i _ _
  simp [flipSide,List.getElem_reverse,reverseSwap]
  apply congrArg v
  apply Fin.ext
  simp [Fin.rev]
  omega

theorem face (f : δ → Pair) (v : Row δ m) : bottom f (reverseSwap v) = top f v := by
  rw [bottom,reversed,top]
  exact congrArg (fun t ↦ side f (List.ofFn t)) (reverseSwap.left_inv v)

theorem preserves {p : δ × δ → ℝ} (hp : ∀ i, p i.swap = p i) (v : Row δ m) :
    productMass p (reverseSwap v) = productMass p v := by
  have e := Equiv.prod_comp (Fin.revPerm (n := m)) (fun i ↦ p (v i))
  change (∏ i : Fin m, p (v i.rev).swap) = ∏ i, p (v i)
  simp only [hp]
  exact e

variable [Fintype α] [Fintype ι] [Fintype κ] [Fintype δ]
variable {w : Batch α ι} {B : Prices κ} {M : Code → κ → ℝ} {p : δ × δ → ℝ}
variable {key : α → δ × δ}

def Projects (w : Batch α ι) (key : α → δ × δ) (p : δ × δ → ℝ) :=
  ∀ F : δ × δ → ℝ, ∑ a, w.p a * F (key a) = ∑ i, p i * F i

theorem push (proj : Projects w key p) (G : Row δ m → ℝ) :
    (∑ v, w.law v * G (key ∘ v)) = ∑ x, productMass p x * G x := by
  induction m with
  | zero =>
    simp [productMass,law]
    exact congrArg G (Subsingleton.elim ..)
  | succ m ih =>
    rw [cons_sum,cons_sum]
    have e (a : α) (v : Fin m → α) : key ∘ (Fin.cons a v : Fin (m+1) → α) =
        (Fin.cons (key a) (key ∘ v) : Row δ (m+1)) := by
      funext i
      cases i using Fin.cases <;> simp
    simp only [law_cons,product_cons,e,mul_assoc,← mul_sum]
    refine Eq.trans (sum_congr rfl fun a _ ↦ congrArg (w.p a * ·)
      (ih (fun v ↦ G (Fin.cons (key a) v)))) ?_
    exact proj (fun i ↦ ∑ v, productMass p v * G (Fin.cons i v))

theorem swap_sum (sym : ∀ i, p i.swap = p i) (G : Row δ m → ℝ) :
    (∑ x, productMass p x * G (reverseSwap x)) = ∑ x, productMass p x * G x := by
  rw [← Equiv.sum_comp reverseSwap (fun x ↦ productMass p x * G x)]
  simp only [preserves sym]

def perUnit (f : δ → Pair) (z : ℝ) (a b : ℕ) (u : δ × δ) :=
  (z^(a+b)*shuffles (f u.1)) * (z^(a+b)*shuffles (f u.2))

def comparison {g a b : ℕ} {r : ℝ} {pick : ι → κ} {L R : α → ℝ} {f : δ → Pair}
    (hr : SmallRoot g r) (rows : ∀ p, B.Row (Cuts.rate g) (den g r) p (M p))
    (hp : ∀ i, 0 ≤ p i) (sym : ∀ i, p i.swap = p i) (proj : Projects w key p)
    (hl : Local M (Cuts.rate g) (den g r) w key pick L p f)
    (hu : Local M (Cuts.rate g) (den g r) w key pick R (perUnit f (Cuts.rate g) a b) f)
    (m : ℕ) : Comparisons M (Cuts.rate g) (den g r) w pick L R f a b m where
  p := productMass p
  nn _ := prod_nonneg fun _ _ ↦ hp _
  norm := by simpa [law_norm] using (push proj (m := m) (fun _ ↦ 1)).symm
  left v := reverseSwap (key ∘ v)
  right v := key ∘ v
  same G := (push proj (fun x ↦ G (reverseSwap x))).trans
    ((swap_sum sym G).trans (push proj G).symm)
  lhs := by
    intro G hg
    refine (extend_local hr rows hp hl m (fun x ↦ G (reverseSwap x))
      (fun x ↦ hg _)).trans_eq ?_
    rw [← Equiv.sum_comp reverseSwap (fun x ↦ productMass p x *
      tally M (Cuts.rate g) (den g r) (bottom f x) (G x))]
    simp only [preserves sym,face]
  rhs := extend_local hr rows (fun i ↦ (mul_pos
    (mul_pos (pow_pos (positive hr).1 _) (shuffles_pos _))
    (mul_pos (pow_pos (positive hr).1 _) (shuffles_pos _))).le) hu m

end
end Domino.Transport.Batch
