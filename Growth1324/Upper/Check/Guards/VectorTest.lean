import Growth1324.Upper.Check.Guards.BlockTest

open Assembly FreeRound ExactGap Signed
namespace Coefficient

abbrev Field := Fin 26
abbrev Row := Field → ℚ

def unpack (v : Vec) : Row := fun j => price (v j)
def eval (f x : Row) : ℚ := ∑ j, f j * x j
def unitRow : Vec := fun j => if j = 0 then U else 0

def mix {J : Type} [Fintype J] (W : J → Row) (a : J → ℚ) : Row :=
  fun j => ∑ k, W k j * a k

def axis (k : Field) : Row := fun j => if j = k then 1 else 0

theorem eval_mix {J : Type} [Fintype J] (f : Row) (W : J → Row) (a : J → ℚ) :
    eval f (mix W a) = ∑ k, eval f (W k) * a k := by
  simp only [eval,mix,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem eval_word (φ v : Vec) :
    eval (unpack φ) (unpack v) = ExactGap.val (dot v φ) := by
  simp only [eval,unpack,price,ExactGap.val,dot,Int.cast_sum,Int.cast_mul]
  rw [div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_mul_div_comm,← div_eq_mul_inv,pow_two,mul_comm (φ j : ℚ)]

theorem eval_unit (φ : Vec) (h : unpack φ 0 = 1) :
    eval (unpack φ) (unpack unitRow) = 1 := by
  have hu := posU.ne'
  have a : unpack unitRow = axis 0 := by
    funext j
    by_cases hj : j = 0 <;> simp [unpack,unitRow,axis,price,hj,hu]
  rw [a]
  simp [eval,axis,mul_ite,h]

variable {n : ℕ} (b : PayCheck.Book n) (D : Tier n) (v : Block D)

structure Expansion (D : Tier n) where
  F : Fin 8 → Fin D.l → Row
  R : Fin 8 → Fin D.l → Row

variable (E : Expansion D)

/-- Checked for each tier independently of all blocks. -/
def basis :=
  PayCheck.every fun i : Fin n => decide (∀ r l,
    eval (unpack (b.φ i)) (E.F r l) = D.extra (r,i) l ∧
    eval (unpack (b.φ i)) (E.R r l) = D.major (r,i) l)

def inject (x : Pay (Col D.k)) (r : Fin 8) : Row :=
  mix (fun j => axis (D.pick j)) (fun j => x (r,j))

def input (r : Fin 8) : Row := fun j =>
  inject D v.x r j + mix (E.F r) v.a j

def result (r : Fin 8) : Row := fun j =>
  inject D (qmv (fun i => dyad 40 (D.A i)) v.x) r j +
    v.g * dyad (10 + D.t) (D.c r) j + mix (E.R r) v.a j

theorem eval_inject (x : Pay (Col D.k)) (r : Fin 8) (i : Fin n) :
    eval (unpack (b.φ i)) (inject D x r) =
      qmv (qslots (phiQ b D.pick)) x (r,i) := by
  have ha (k : Field) : eval (unpack (b.φ i)) (axis k) = unpack (b.φ i) k := by
    simp [eval,axis,mul_ite]
  rw [inject,eval_mix,qmv,Fintype.sum_prod_type]
  simp only [ha,qslots,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero]
  norm_num [unpack,price,phiQ,dyad,U]

theorem eval_input (h : basis b D E = true) (r : Fin 8) (i : Fin n) :
    eval (unpack (b.φ i)) (input D v E r) = inputQ b D v (r,i) := by
  have hF := of_decide_eq_true (PayCheck.all_sites.mp h i)
  unfold input eval
  simp only [mul_add,Finset.sum_add_distrib]
  rw [← eval,← eval,eval_inject,eval_mix,inputQ]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun l _ =>
    congrArg (· * v.a l) (hF r l).1)

theorem eval_result (h : basis b D E = true) (r : Fin 8) (i : Fin n) :
    eval (unpack (b.φ i)) (result D v E r) = resultQ b D v (r,i) := by
  have hR := of_decide_eq_true (PayCheck.all_sites.mp h i)
  have hc : unpack (b.φ i) = phiQ b (Function.Embedding.refl _) i := by
    funext j
    norm_num [unpack,price,phiQ,dyad,U]
  unfold result eval
  simp only [mul_add,Finset.sum_add_distrib]
  rw [← eval,← eval,← eval,eval_inject,eval_mix,resultQ]
  refine congrArg₂ (· + ·) (congrArg (_ + ·) ?_) ?_
  · rw [hc,eval,potQ,qmv,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  exact Finset.sum_congr rfl fun l _ => congrArg (· * v.a l) (hR r l).2

end Coefficient
