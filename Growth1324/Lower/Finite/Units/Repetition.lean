module

public import Growth1324.Lower.Finite.Units.UnitLimit

/-! # Repeating a one-unit reference comparison -/
@[expose] public section
namespace Domino.Transport.Batch
open Finset Real Motif Motif.Column Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
noncomputable section

variable {α ι κ δ : Type} [Fintype α] [Fintype ι] [Fintype κ] [Fintype δ]
variable {w : Batch α ι} {B : Prices κ} {M : Code → κ → ℝ}
variable {g m : ℕ} {r z d : ℝ}

def labels (w : Batch α ι) (pick : ι → κ) (a : α) :=
  (w.word a).map (fun i ↦ pick i.1)

def Local (M : Code → κ → ℝ) (z d : ℝ) (w : Batch α ι)
    (key : α → δ × δ) (pick : ι → κ) (F : α → ℝ)
    (p : δ × δ → ℝ) (f : δ → Pair) :=
  ∀ G : δ × δ → List κ → ℝ, (∀ t u, 0 ≤ G t u) →
    (∑ a, w.p a * exp (F a) * G (key a) (w.labels pick a)) ≤
      ∑ j, p j * tally M z d (side f [j]) (G j)

def productMass (p : δ × δ → ℝ) (v : Row δ m) := ∏ i, p (v i)

theorem tally_append (M : Code → κ → ℝ) (z d : ℝ) (l k : List Forest) (F : List κ → ℝ) :
    tally M z d (l ++ k) F =
    tally M z d l (fun u ↦ tally M z d k (fun v ↦ F (u ++ v))) := by
  let A (a : Forest) (G : List κ → ℝ) :=
    partition z d (nodes a) (Motif.Context.code a) (fun xs ↦ paint M xs G)
  simp only [← tally_eq M z d A (fun _ _ ↦ rfl)]
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,ribbon,ribbon]
    apply congrArg (A a)
    funext w
    rw [ih]
    simp only [List.append_assoc]

omit [Fintype δ] in
theorem product_cons (p : δ × δ → ℝ) (a : δ × δ) (v : Row δ m) :
    productMass p (Fin.cons a v : Row δ (m+1)) = p a * productMass p v := by
  simp only [productMass,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

omit [Fintype δ] in
theorem top_cons (f : δ → Pair) (a : δ × δ) (v : Row δ m) :
    top f (Fin.cons a v : Row δ (m+1)) = side f [a] ++ top f v := by
  simp [top,List.ofFn_succ,side]
/-- For a small root, valid rows and nonnegative weights, a one-unit comparison extends to any number of independent units. -/
theorem extend_local (hr : SmallRoot g r)
    (rows : ∀ p, B.Row (Cuts.rate g) (den g r) p (M p))
    {key : α → δ × δ} {pick : ι → κ} {F : α → ℝ} {p : δ × δ → ℝ} {f : δ → Pair}
    (hp : ∀ i, 0 ≤ p i) (h : Local M (Cuts.rate g) (den g r) w key pick F p f) (m : ℕ) :
    Reference M (Cuts.rate g) (den g r) w (fun v : Fin m → α ↦ key ∘ v) pick F
      (productMass p) (top f) := by
  induction m with
  | zero =>
    intro G _
    simp [law,credits,tape,productMass,top,side,tally,parts,paint]
    exact le_of_eq (congrArg (fun t ↦ G t []) (Subsingleton.elim ..))
  | succ m ih =>
    intro G hg
    let T (j : δ × δ) (u : List κ) := ∑ v : Row δ m, productMass p v *
      tally M (Cuts.rate g) (den g r) (top f v) (fun t ↦ G (Fin.cons j v) (u ++ t))
    have ht : ∀ j u, 0 ≤ T j u := fun _ _ ↦ sum_nonneg fun _ _ ↦
      mul_nonneg (prod_nonneg fun _ _ ↦ hp _) (tally_nn M hr rows _ fun _ ↦ hg _ _)
    rw [cons_sum,cons_sum]
    refine le_trans ?_ ((h T ht).trans_eq ?_)
    · refine sum_le_sum fun a _ ↦ ?_
      have t := ih (fun v u ↦ G (Fin.cons (key a) v) (w.labels pick a ++ u))
        (fun _ _ ↦ hg _ _)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left t
        (mul_nonneg (w.nonneg a) (exp_pos _).le))
      rw [mul_sum]
      refine sum_congr rfl fun v _ ↦ ?_
      have e : key ∘ (Fin.cons a v : Fin (m+1) → α) =
          (Fin.cons (key a) (key ∘ v) : Row δ (m+1)) := by
        funext i
        cases i using Fin.cases <;> simp
      simp only [law_cons,tape_cons,credits_cons,exp_add,e,List.map_append,labels]
      ring
    · refine sum_congr rfl fun j _ ↦ ?_
      simp only [T,tally_all,top_cons,tally_append,product_cons,mul_assoc,mul_sum]

end
end Domino.Transport.Batch
