module

public import Growth1324.Lower.Staircase.BoundedWeight
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Physical weights of fixed-width columns at arbitrary height

A reflected unit has equal sizes on its two sides. These sizes can
grow independently of the height. Each connector between two columns
contributes one further cell whose size can vary across interfaces.
-/
@[expose] public section
namespace Domino.Transfer
open Finset
open scoped Classical
noncomputable section
attribute [local instance] fintypePerm

abbrev Tile (m : ℕ) := Cell m false × Cell m false

variable {m n : ℕ} {z : ℝ} {s : Finset ℕ}

def tile (z : ℝ) (x : Tile m) := z^m * z^m * multiplicity x.1 x.2

def follow (z : ℝ) (s : Finset ℕ) (x y : Tile m) :=
  connector z s x.2 y.1 * tile z y

def rest (z : ℝ) (s : Finset ℕ) (n : ℕ) (x : Tile m) :=
  ∑ v : Fin n → Tile m, ∏ i : Fin n, follow z s ((Fin.cons x v : Fin (n+1) → Tile m) i.castSucc) (v i)

def physical (z : ℝ) (s : Finset ℕ) (m n : ℕ) :=
  ∑ v : Fin (n+1) → Tile m, (∏ i, tile z (v i)) *
    ∏ i : Fin n, connector z s (v i.castSucc).2 (v i.succ).1

def blank : Cell 0 false := ⟨Equiv.refl _,fun i ↦ Fin.elim0 i,by simp⟩

theorem blank_edge (q : Cell m false) : (1:ℝ) ≤ multiplicity blank q := by
  have h : Nonempty (Edge blank q) := ⟨⟨⟨∅,by simp⟩,fun i ↦ Fin.elim0 i⟩⟩
  exact_mod_cast (show 1 ≤ multiplicity blank q from Nat.card_pos)

private theorem separate {α : Type} [Fintype α] (f : (Fin (n+1) → α) → ℝ) :
    ∑ v, f v = ∑ x : α, ∑ v : Fin n → α, f (Fin.cons x v) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) ↦ α)) f,Fintype.sum_prod_type]
  rfl

theorem physical_eq (z : ℝ) (s : Finset ℕ) (m n : ℕ) :
    physical z s m n = ∑ x : Tile m, tile z x * rest z s n x := by
  rw [physical,separate]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [rest,mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,follow,prod_mul_distrib]
  ring

theorem rest_succ (z : ℝ) (s : Finset ℕ) (n : ℕ) (x : Tile m) :
    rest z s (n+1) x = ∑ y, follow z s x y * rest z s n y := by
  rw [rest,separate]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [rest,mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.castSucc_zero,Fin.castSucc_succ]

private theorem fix_size (hz : 0 ≤ z) (hm : m ∈ s)
    {f : Vector} (hf : ∀ i ∈ s, ∀ p, 0 ≤ f i p) (p : Cell m false) :
    z^m * ∑ q, (multiplicity p q : ℝ) * f m q ≤ step z s f m p := by
  rw [step]
  refine single_le_sum (f := fun i ↦ z^i * ∑ q, (multiplicity p q : ℝ) * f i q) ?_ hm
  exact fun i hi ↦ mul_nonneg (pow_nonneg hz i) (sum_nonneg fun q _ ↦
    mul_nonneg (Nat.cast_nonneg (multiplicity p q)) (hf _ hi q))

private theorem allocation {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : d ≤ e) : a * (b*b*c) * d ≤ b * (a * (b * (c*e))) := by
  apply (mul_le_mul_of_nonneg_left h (mul_nonneg ha (mul_nonneg (mul_nonneg hb hb) hc))).trans_eq
  ring

private theorem restrict_tile (hz : 0 ≤ z) (hm : m ∈ s)
    (K f : Vector) (hk : ∀ i ∈ s, ∀ p, 0 ≤ K i p) (hf : ∀ i ∈ s, ∀ p, 0 ≤ f i p)
    (D : Tile m → ℝ) (bound : ∀ x, D x ≤ f m x.2) :
    (∑ x : Tile m, K m x.1 * tile z x * D x) ≤ mass z s K f := by
  rw [mass,Fintype.sum_prod_type]
  refine le_trans ?_ (single_le_sum (f := fun i ↦ z^i * ∑ p, K i p * step z s f i p)
    (fun i hi ↦ mul_nonneg (pow_nonneg hz i)
    (sum_nonneg fun p _ ↦ mul_nonneg (hk _ hi p) (step_nn hz hf _ _))) hm)
  rw [mul_sum]
  refine sum_le_sum fun p _ ↦ ?_
  have le := fix_size hz hm hf p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    le (hk m hm p)) (pow_nonneg hz _))
  simp only [mul_sum]
  refine sum_le_sum fun q _ ↦ ?_
  exact allocation (hk _ hm p) (pow_nonneg hz _) (Nat.cast_nonneg _) (bound (p,q))

theorem iterate_nn (hz : 0 ≤ z) (s : Finset ℕ) (h : ℕ) (j : ℕ) (p : Cell j false) :
    0 ≤ (step z s)^[h] 1 j p := by
  induction h generalizing j with
  | zero => exact zero_le_one
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    exact step_nn hz (fun _ _ ↦ ih _) _ _

theorem rest_le (hz : 0 ≤ z) (hm : m ∈ s) (n : ℕ) (x : Tile m) :
    rest z s n x ≤ (step z s)^[3*n] 1 m x.2 := by
  induction n generalizing x with
  | zero => simp [rest]
  | succ n ih =>
    rw [rest_succ,Nat.mul_succ,Nat.add_comm (3*n) 3,Function.iterate_add_apply]
    let K : Vector := fun _ p ↦ connector z s x.2 p
    have hk : ∀ i ∈ s, ∀ p, 0 ≤ K i p := by
      intro i _ p
      exact sum_nonneg fun l _ ↦ mul_nonneg (pow_nonneg hz _)
        (sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    refine (restrict_tile hz hm K _ hk (fun _ _ ↦ iterate_nn hz s (3*n) _)
      (rest z s n) ih).trans_eq ?_
    change _ = step z s (step z s (step z s ((step z s)^[3*n] 1))) m x.2
    rw [two]
    rfl

/-- The bound is uniform in both the common side size and the
connector cutoff provided `m ∈ s`. Height `n+1` gives `n` interfaces. -/
theorem physical_le (hz : 0 ≤ z) (hl : stanleyWilf1324*z < 1)
    (hm : m ∈ s) (n : ℕ) :
    physical z s m n ≤ ((1-stanleyWilf1324*z)⁻¹)^(3*n+2) := by
  let f := (step z s)^[3*n] 1
  have hf : ∀ i ∈ s, ∀ p, 0 ≤ f i p := fun i _ ↦ iterate_nn hz s _ _
  have le := restrict_tile hz hm 1 f (fun _ _ _ ↦ zero_le_one) hf
    (rest z s n) (rest_le hz hm n)
  rw [physical_eq]
  simp only [Pi.one_apply,one_mul] at le
  have bd := uniform_bound hz hl s (3*n+2) 0 blank
  rw [pow_zero,one_mul] at bd
  refine le.trans (le_trans ?_ bd)
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply',mass]
  change _ ≤ step z s (step z s f) 0 blank
  conv_rhs => rw [step]
  refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (sum_le_sum fun p _ ↦ ?_) (pow_nonneg hz i)
  exact mul_le_mul_of_nonneg_right (blank_edge p) (step_nn hz hf _ _)

end
end Domino.Transfer
