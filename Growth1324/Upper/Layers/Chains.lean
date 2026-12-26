import Growth1324.Upper.Layers.Supersolution
import Growth1324.Shared.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open StanleyWilf Charge RootCut
noncomputable section
namespace Walk

variable {z : ℝ} {N : ℕ} {v w : Forest → ℝ}

theorem op_mono (hz : 0 ≤ z) (h : v ≤ w) : op z N v ≤ op z N w := by
  intro f
  exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h u) (pow_nonneg hz _)) (Nat.cast_nonneg _)

theorem op_nonneg (hz : 0 ≤ z) (h : 0 ≤ v) : 0 ≤ op z N v := by
  intro f
  exact Finset.sum_nonneg fun u _ =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hz _) (h u))

def total (z : ℝ) (N : ℕ) : ℕ → Forest → ℝ
  | 0, _ => 1
  | m+1, f => 1 + op z N (total z N m) f

theorem total_pos (hz : 0 ≤ z) (m : ℕ) (f : Forest) : 1 ≤ total z N m f := by
  induction m generalizing f with
  | zero => exact le_rfl
  | succ m ih =>
    rw [total]
    exact le_add_of_nonneg_right (op_nonneg hz (fun u => zero_le_one.trans (ih u)) f)

theorem total_mono (hz : 0 ≤ z) (N : ℕ) : Monotone (total z N) := by
  apply monotone_nat_of_le_succ
  intro m
  induction m with
  | zero => exact fun f => total_pos hz 1 f
  | succ m ih =>
    intro f
    change 1 + op z N (total z N m) f ≤ 1 + op z N (total z N (m+1)) f
    exact add_le_add le_rfl (op_mono hz ih f)

theorem expand (z : ℝ) (N m : ℕ) (f : Forest) :
    total z N m f = ∑ j ∈ Finset.range (m+1), (op z N)^[j] (fun _ => 1) f := by
  induction m generalizing f with
  | zero => simp [total]
  | succ m ih =>
    rw [total,Finset.sum_range_succ',add_comm]
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,op,ih]
    simp_rw [Finset.mul_sum]
    exact congrArg (· + 1) Finset.sum_comm

theorem iterate_le (D : Input) (N m : ℕ) :
    total (x D.α D.y) N m ≤ normPrice D.α D.H := by
  induction m with
  | zero =>
    intro f
    exact (le_add_of_nonneg_right (op_nonneg (x_nonneg D)
      (fun u => (positive D u).le) f)).trans (supersolution D N f)
  | succ m ih =>
    intro f
    rw [total]
    exact (add_le_add le_rfl (op_mono (x_nonneg D) ih f)).trans (supersolution D N f)

open scoped Classical

abbrev Edge := SourceOrder.Source

def fiberSet (f u : Forest) : Finset (Fiber f u) :=
  let _ : Fintype (Fiber f u) := @Fintype.ofFinite _ (finiteFiber f u)
  Finset.univ

def forget {f : Forest} (p : Σ u, Fiber f u) : Edge := p.2.val.val

theorem forget_inj (f : Forest) : Function.Injective (forget (f := f)) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ h
  change a.val.val = b.val.val at h
  have e : u = v := a.property.symm.trans
    ((congrArg SourceOrder.Source.second h).trans b.property)
  subst v
  have k : a = b := Subtype.ext (Subtype.ext h)
  rw [k]

def edges (N : ℕ) (f : Forest) : Finset Edge :=
  ((outputs N).sigma (fiberSet f)).image forget

theorem edge_mem (N : ℕ) (f : Forest) (a : Edge) :
    a ∈ edges N f ↔ a.first = f ∧ 0 < vertices a.second ∧ vertices a.second ≤ N := by
  simp only [edges,Finset.mem_image]
  constructor
  · rintro ⟨⟨u,h⟩,r,rfl⟩
    refine ⟨h.val.property,?_⟩
    change 0 < vertices h.val.val.second ∧ vertices h.val.val.second ≤ N
    rw [h.property]
    exact (mem _ _).mp (Finset.mem_sigma.mp r).1
  rintro ⟨h,k⟩
  refine ⟨⟨a.second,⟨⟨a,h⟩,rfl⟩⟩,Finset.mem_sigma.mpr ⟨(mem _ _).mpr k,?_⟩,rfl⟩
  let _ : Fintype (Fiber f a.second) := @Fintype.ofFinite _ (finiteFiber f a.second)
  exact Finset.mem_univ (⟨⟨a,h⟩,rfl⟩ : Fiber f a.second)

theorem edge_sum (z : ℝ) (N : ℕ) (v : Forest → ℝ) (f : Forest) :
    (∑ a ∈ edges N f, z ^ vertices a.second * v a.second) = op z N v f := by
  rw [edges,Finset.sum_image (forget_inj f).injOn,Finset.sum_sigma,op]
  apply Finset.sum_congr rfl
  intro u _
  let _ : Fintype (Fiber f u) := @Fintype.ofFinite _ (finiteFiber f u)
  change (∑ a : Fiber f u, z ^ vertices a.val.val.second * v a.val.val.second) = _
  have eq (a : Fiber f u) := a.property
  simp_rw [eq]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Charge.multiplicity,Nat.card_eq_fintype_card]

variable {A : Type}

def branch (s : Finset A) (t : A → Finset (List A)) : Finset (List A) :=
  insert [] ((s.sigma (fun a => t a)).image (fun p => p.1 :: p.2))

theorem branch_mem (s : Finset A) (t : A → Finset (List A)) (a : A) (l : List A) :
    a :: l ∈ branch s t ↔ a ∈ s ∧ l ∈ t a := by
  simp only [branch,Finset.mem_insert,List.cons_ne_nil,false_or,Finset.mem_image]
  constructor
  · rintro ⟨⟨b,r⟩,h,e⟩
    change b :: r = a :: l at e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact Finset.mem_sigma.mp h
  exact fun h => ⟨⟨a,l⟩,Finset.mem_sigma.mpr h,rfl⟩

def weight (k : A → ℕ) (l : List A) := (l.map k).sum

theorem branch_sum (s : Finset A) (t : A → Finset (List A)) (z : ℝ) (k : A → ℕ) :
    (∑ l ∈ branch s t, z ^ weight k l) =
      1 + ∑ a ∈ s, z ^ k a * ∑ l ∈ t a, z ^ weight k l := by
  have inj : Function.Injective (fun p : Σ _ : A, List A => p.1 :: p.2) := by
    rintro ⟨a,l⟩ ⟨b,r⟩ h
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    rfl
  rw [branch,Finset.sum_insert (by simp),Finset.sum_image inj.injOn,Finset.sum_sigma]
  simp only [weight,List.map_nil,List.sum_nil,pow_zero,List.map_cons,List.sum_cons,
    pow_add,Finset.mul_sum]

def cost (a : Edge) := vertices a.second

def chains (N : ℕ) : ℕ → Forest → Finset (List Edge)
  | 0, _ => {[]}
  | m+1, f => branch (edges N f) (fun a => chains N m a.second)

theorem chain_sum (z : ℝ) (N m : ℕ) (f : Forest) :
    (∑ l ∈ chains N m f, z ^ weight cost l) = total z N m f := by
  induction m generalizing f with
  | zero => simp [chains,weight,total]
  | succ m ih =>
    rw [chains,branch_sum,total,← edge_sum]
    simp_rw [ih,cost]

def lengthOf (l : List Edge) := 1 + weight cost l

theorem chain_bound (D : Input) (N m : ℕ) :
    (∑ l ∈ chains N m leaf, x D.α D.y ^ lengthOf l) ≤ x D.α D.y / D.α := by
  simp only [lengthOf,pow_add,pow_one,← Finset.mul_sum,chain_sum]
  have h := mul_le_mul_of_nonneg_left (iterate_le D N m leaf) (x_nonneg D)
  rw [initial,← mul_div_assoc,mul_one] at h
  exact h

end Walk
