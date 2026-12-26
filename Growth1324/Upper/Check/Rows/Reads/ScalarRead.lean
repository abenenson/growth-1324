import Growth1324.Upper.Check.Rows.Blocks.BlockReceipt

open Assembly Coefficient Packed
namespace ReadZ

variable {n : ℕ} (D : Tier n)

structure Layout (D : Tier n) where
  h : ℕ
  f : ℕ
  F : Fin 8 → Fin D.l → FreeRound.Vec
  inv : Field → Option (Fin D.k)

variable (d : BlockZ.Data D) (S : Layout D) (x : BlockZ.Input D)

/-- Check that the input and extra product exponents agree and equal the 40-bit price exponent plus S.h. -/
def aligned := decide (d.r+1 = 40+S.h ∧ S.f + d.a = d.r+1)

def FitsF := d.F = fun s l => dyad S.f (S.F s l)

def inverse := decide (∀ i j, S.inv i = some j ↔ i = D.pick j)

def takeX (s : Fin 8) (i : Field) :=
  (S.inv i).elim 0 (fun j => x.X (s,j))

def num (s : Fin 8) (i : Field) :=
  takeX D S x s i + ∑ l, x.B l * S.F s l i

def scalar (s : Fin 8) (w : FreeRound.Vec) :=
  PayCheck.every fun i => decide (num D S x s i = w i * base S.h)

theorem select {M : Type} [AddCommMonoid M] (g : Fin D.k → M)
    (hi : inverse D S = true) (i : Field) :
    (∑ j, if i = D.pick j then g j else 0) = (S.inv i).elim 0 g := by
  unfold inverse at hi
  rw [decide_eq_true_eq] at hi
  have eq := hi i
  cases e : S.inv i with
  | none =>
    have h (j : Fin D.k) : i ≠ D.pick j := by simp [← eq j,e]
    simp [h]
  | some k =>
    have h := (eq k).mp e
    simp [h,EmbeddingLike.apply_eq_iff_eq]

theorem injectSpec (hi : inverse D S = true) (s : Fin 8) (i : Field) :
    inject D (BlockZ.block D d x).x s i =
      (takeX D S x s i : ℚ) / 2^(d.r+1) := by
  simp only [inject,Coefficient.mix,axis,ite_mul,one_mul,zero_mul,BlockZ.block,dyad,
    select D S (fun j => (x.X (s,j) : ℚ) / 2^(d.r+1)) hi i,takeX]
  cases S.inv i <;> simp

theorem extraSpec (ha : aligned D d S = true) (hf : FitsF D d S)
    (s : Fin 8) (i : Field) :
    mix ((BlockZ.expansion D d).F s) (BlockZ.block D d x).a i =
      ((∑ l, x.B l * S.F s l i : ℤ) : ℚ) / 2^(d.r+1) := by
  obtain ⟨_,h⟩ := of_decide_eq_true ha
  unfold FitsF at hf
  simp only [Coefficient.mix,BlockZ.expansion,hf,BlockZ.block,dyad,Int.cast_sum]
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [← div_eq_mul_inv,div_mul_div_comm,← pow_add,h,Int.cast_mul,mul_comm (x.B l : ℚ)]

theorem fieldSpec (ha : aligned D d S = true) (hf : FitsF D d S)
    (hi : inverse D S = true) (s : Fin 8) (w : FreeRound.Vec) (i : Field) :
    input D (BlockZ.block D d x) (BlockZ.expansion D d) s i = unpack w i ↔
      num D S x s i = w i * base S.h := by
  rw [input,injectSpec D d S x hi,extraSpec D d S x ha hf,← add_div,
    (of_decide_eq_true ha).1,unpack,BlockZ.scaledPrice S.h,BlockZ.scaled,
    div_left_inj₀ (by positivity),← Int.cast_add,Int.cast_inj]
  rfl

theorem scalarSpec (ha : aligned D d S = true) (hf : FitsF D d S)
    (hi : inverse D S = true) (s : Fin 8) (w : FreeRound.Vec) :
    scalar D S x s w = true ↔
    PayCheck.every (fun i => decide
      (input D (BlockZ.block D d x) (BlockZ.expansion D d) s i = unpack w i)) = true := by
  simp only [scalar,PayCheck.all_sites,decide_eq_true_eq,fieldSpec D d S x ha hf hi]

end ReadZ
