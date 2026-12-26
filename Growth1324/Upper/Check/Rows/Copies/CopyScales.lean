import Growth1324.Upper.Check.Rows.Reads.ReadReceipt

open Coefficient Assembly Packed BlockZ
namespace CopyZ

def value (a : ℕ) (x : ℤ) := (x : ℚ) / 2^a

theorem raiseScale (a r : ℕ) (h : a ≤ 40+r) (x : ℤ) :
    value a x = scaled r (x * base (40+r-a)) := by
  unfold value scaled base
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc,← pow_add,
    Nat.sub_add_cancel h]

theorem product (a b : ℕ) (x y : ℤ) :
    value a x * value b y = value (a+b) (x*y) := by
  simp only [value,div_mul_div_comm,pow_add,Int.cast_mul]

theorem price40 (x : ℤ) : ExactGap.price x = value 40 x := by
  norm_num [ExactGap.price,ExactGap.U,value]

theorem priceEq (x y : ℤ) : ExactGap.price x = ExactGap.price y ↔ x = y := by
  rw [price40,price40,value,value,div_left_inj₀ (by positivity),Int.cast_inj]

theorem sign (a : ℕ) (x : ℤ) : 0 ≤ value a x ↔ 0 ≤ x := by
  rw [value,le_div_iff₀ (by positivity),zero_mul]
  exact_mod_cast Iff.rfl

structure Layout (m : ℕ) where
  h : ℕ
  g : ℕ
  e : ℕ
  beta : ℕ
  H : Fin m → FreeRound.Vec
  V : FreeRound.Vec
  k : ℕ
  pick : Fin k ↪ Field
  cap : Fin k → ℤ
  t : ℕ
  b : ℕ
  C : Fin k → ℤ

variable {m : ℕ} (D : Layout m)

def nr := max D.h (D.g - 40)
def fr := D.g + D.e - 40
def q (G : ℤ) := (G * base (40+nr D-D.g))^2

def entry (i : Fin m) (j : Fin D.k) :=
  D.H i (D.pick j) * base (nr D - D.h)

def row (i : ℕ) (j : Fin D.k) := if h : i < m then entry D ⟨i,h⟩ j else 0
def subvec (v : FreeRound.Vec) (j : Fin D.k) := v (D.pick j)
def imageZ (v : FreeRound.Vec) (i : ℕ) := BlockZ.dot (subvec D v) (row D i)
def absent := decide (∀ j : Field, (∀ l, D.pick l ≠ j) → ∀ i, D.H i j = 0)

theorem evalSpec (ha : absent D = true) (v : FreeRound.Vec) (i : Fin m) :
    eval (unpack v) (dyad D.h (D.H i)) = scaled (nr D) (imageZ D v i.val) := by
  have h : D.h ≤ nr D := le_max_left _ _
  unfold absent at ha
  rw [decide_eq_true_eq] at ha
  rw [eval,imageZ,BlockZ.dot,← sumScaled]
  symm
  refine Fintype.sum_of_injective D.pick D.pick.injective _ _ ?_ ?_
  · intro j hj
    have z := ha j (fun l e => hj ⟨l,e⟩) i
    simp [dyad,z]
  intro j
  simp only [subvec,row,dite_eq_left i.isLt,entry,unpack,price40]
  change _ = value 40 _ * value D.h _
  rw [product,raiseScale _ (nr D) (by omega),Nat.add_sub_add_left,mul_assoc]

theorem normSpec (ha : absent D = true) (v : FreeRound.Vec) (G : ℤ) :
    Coefficient.sq (fun i => eval (unpack v) (dyad D.h (D.H i))) ≤ (value D.g G)^2 ↔
      squares m (imageZ D v) ≤ q D G := by
  have hg : D.g ≤ 40+nr D := by unfold nr; omega
  simp only [Coefficient.sq,evalSpec D ha,scaledSquares]
  rw [Folded.Error.squares_sum,← Fin.sum_univ_eq_sum_range,raiseScale _ _ hg,
    scaled,div_pow,div_le_div_iff_of_pos_right (by positivity),← Int.cast_pow,Int.cast_le]
  rfl

end CopyZ
