import Growth1324.Upper.Check.Rows.Blocks.SignRange

open Packed
namespace BlockZ

def middle (m j : ℕ) := decide (j = 2*m-1)

def squareTest (t m : ℕ) (y q : ℤ) :=
  if m = 0 then decide (0 ≤ q)
  else
    let n := 2*m+2*m-1
    test (base ((t+1)*(2*m-1)) * (2*q) - y*y)
      (bias t n) (mask t n (middle m) (fun _ => t)) (target t n (middle m))

def room (t m b : ℕ) (q : ℤ) :=
  decide (3*m*(b*b) < 2^t ∧ 2*q.natAbs + 2*m*(b*b) < 2^t)

theorem spread {m b : ℕ} {x : Packed.Vec} (hx : ∀ i, i < m → (x i).natAbs ≤ b)
    (j : ℕ) : (coeff (2*m) (mirror m x) j).natAbs ≤ 2*m*(b*b) := by
  have h (i : ℕ) (hi : i < 2*m) : (mirror m x i).natAbs ≤ b := by
    unfold mirror
    split <;> exact hx _ (by omega)
  apply sum_bound
  intro i hi
  rw [Int.natAbs_mul]
  apply Nat.mul_le_mul (h i hi)
  unfold shifted
  split
  · exact h _ (by omega)
  · exact Nat.zero_le _
/-- For a bounded vector with room for the test, its packed mirror passes exactly when the sum of squares is at most q. -/
theorem ms {m b t : ℕ} {x : Packed.Vec} {y q : ℤ}
    (hy : y = pack (t+1) (2*m) (mirror m x))
    (hx : ∀ i, i < m → (x i).natAbs ≤ b) (hr : room t m b q = true) :
    squareTest t m y q = true ↔ squares m x ≤ q := by
  by_cases hm : m = 0
  · simp [hm,squareTest,squares,total]
  let n := 2*m+2*m-1
  let a := shifted 1 (2*m-1) (fun _ => 2*q)
  let f := fun j => a j + (-1) * coeff (2*m) (mirror m x) j
  have p : base ((t+1)*(2*m-1)) * (2*q) - y*y = pack (t+1) n f := by
    have one : pack (t+1) 1 (fun _ => 2*q) = 2*q := by simp [pack]
    unfold f a n
    rw [pack_add,pack_mul,shifted_pack (by omega : 2*m-1+1 ≤ 2*m+2*m-1),
      one,square_pack,hy,neg_one_mul,sub_eq_add_neg]
  have g (j : ℕ) (_ : j < n) : |f j| < base t := by
    have h := spread hx j
    have r := (of_decide_eq_true hr).2
    have z : (a j).natAbs ≤ 2*q.natAbs := by
      unfold a shifted
      split
      · rw [Int.natAbs_mul]
        exact le_rfl
      exact Nat.zero_le _
    unfold f base
    rw [neg_one_mul,abs_lt]
    omega
  have i : 2*m-1 < n := by unfold n; omega
  have e : f (2*m-1) = 2*q - 2*squares m x := by
    have aa : a (2*m-1) = 2*q := ite_eq_left (by omega)
    unfold f
    rw [aa,center,neg_one_mul,sub_eq_add_neg]
  rw [squareTest,ite_eq_right hm]
  dsimp only
  rw [(range (middle m) (fun _ => t) p g (fun _ _ _ => le_rfl)).2]
  constructor
  · intro all
    have h := (all _ i (by simp [middle])).1
    omega
  intro h j hj sel
  have z := abs_lt.mp (g j hj)
  simp only [middle,decide_eq_true_eq] at sel
  subst j
  unfold inside
  omega

end BlockZ
