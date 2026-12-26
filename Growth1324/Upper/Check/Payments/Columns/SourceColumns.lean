import Growth1324.Upper.Check.Payments.Rows.PackedPrices
namespace PayPack

/-- Shift the right word by `s*k` bits, add the left word and take the larger size. -/
def combine (s k : ℕ) (l r : Cell) : Cell :=
  (l.1 + Packed.base (s*k)*r.1, max l.2 r.2)

/-- Balanced construction, with the maximum absolute entry computed at the same leaves. -/
def tree (s : ℕ) (β : ℤ) : ℕ → ℕ → Packed.Vec → Cell
  | 0, _, _ => (0,0)
  | fuel+1, n, f =>
    if n = 0 then (0,0) else if n = 1 then (f 0 + β, |f 0|) else
    let k := n/2
    combine s k (tree s β fuel k f) (tree s β fuel (n-k) (fun i => f (k+i)))

theorem treeSpec (s : ℕ) (β : ℤ) (fuel n : ℕ) (f : Packed.Vec) (size : n ≤ fuel) :
    (tree s β fuel n f).1 = Packed.pack s n (fun i => f i + β) ∧
      ∀ i, i < n → |f i| ≤ (tree s β fuel n f).2 := by
  induction fuel generalizing n f with
  | zero => simp [show n = 0 by omega,tree,Packed.pack]
  | succ fuel ih =>
    rw [tree]
    split
    · subst n
      simp [Packed.pack]
    split
    · subst n
      simp [Packed.pack]
    have l := ih (n/2) f (by omega)
    have r := ih (n-n/2) (fun i => f (n/2+i)) (by omega)
    constructor
    · dsimp only [combine]
      rw [l.1,r.1,← Packed.append,Nat.add_sub_of_le (by omega : n/2 ≤ n)]
    intro i hi
    by_cases lt : i < n/2
    · exact le_max_of_le_left (l.2 i lt)
    have z := r.2 (i-n/2) (by omega)
    rw [Nat.add_sub_of_le (by omega : n/2 ≤ i)] at z
    exact le_max_of_le_right z

def source (s n : ℕ) (β : ℤ) (f : Packed.Vec) (c : Cell) :=
  decide (c = tree s β n n f ∧ c.2 ≤ β ∧ c.2 + β < Packed.base s)
/-- An accepted source packs the biased entries, bounds the original entries and fits the stride. -/
theorem sourceSpec {s n : ℕ} {β : ℤ} {f : Packed.Vec} {c : Cell}
    (h : source s n β f c = true) :
    c.1 = Packed.pack s n (fun i => f i + β) ∧
    (∀ i, i < n → |f i| ≤ c.2) ∧ Packed.Fits s n (fun i => f i + β) := by
  obtain ⟨rfl,lo,hi⟩ := of_decide_eq_true h
  have eq := treeSpec s β n n f le_rfl
  refine ⟨eq.1,eq.2,fun i lim => ?_⟩
  have := abs_le.mp (eq.2 i lim)
  dsimp only
  omega

theorem canonical {s n : ℕ} {β : ℤ} {f : Packed.Vec} {c : Cell}
    (h : source s n β f c = true) :
    0 ≤ c.1 ∧ c.1 < Packed.base (s*n) := by
  obtain ⟨eq,_,fit⟩ := sourceSpec h
  rw [eq,← Packed.fits_cast fit]
  refine ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (Packed.digits_lt ?_)⟩
  intro i hi
  have z := (fit i hi).2
  have := Nat.two_pow_pos s
  dsimp only at z
  unfold Packed.base at z
  omega

open FreeRound ExactGap PayCheck
variable {n : ℕ} (e : Contour.Site ≃ Fin n) (q : Weights) (b : Book n)

theorem accum_linear (a : Fin 26 → Fin n → ℤ) (v : Vec) (k : ℕ) (s : Contour.State) :
    accum e q (fun i => ∑ j, v j * a j i) k s =
      ∑ j, v j * accum e q (a j) k s := by
  induction k generalizing s with
  | zero => simp only [accum]
  | succ k ih =>
    rw [accum,ih,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [accum]
    ring

def psiAt (i : Fin n) : Vec := fun j =>
  Q * Q^10 * b.φ i j - (Q-A)*accum e q (fun x => b.φ x j) 10 (Scan.init e i)

def stepFactor := A*U*Q^10
/-- The step test is equivalent to nonnegativity of a difference of two dot products with the indicated scale factor. -/
theorem stepIdentity (v z : Vec) (i : Fin n) :
    0 ≤ dot z (psiAt e q b i) - stepFactor * dot v (b.φ i) ↔
    stepOK (dot v (b.φ i)) (accum e q (fun x => dot z (b.φ x)) 10 (Scan.init e i))
      (dot z (b.φ i)) = true := by
  have eq : dot z (psiAt e q b i) = Q*Q^10*dot z (b.φ i) -
      (Q-A)*accum e q (fun x => dot z (b.φ x)) 10 (Scan.init e i) := by
    unfold dot
    rw [accum_linear e q (fun j x => b.φ x j),Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold psiAt
    ring
  rw [eq,stepOK,decide_eq_true_eq,sub_nonneg,le_sub_iff_add_le]
  rw [show stepFactor * dot v (b.φ i) = A * (U*dot v (b.φ i)) * Q^10 by unfold stepFactor; ring]

end PayPack
