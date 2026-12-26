module

public import Growth1324.Lower.Finite.Jumps.ConsecutiveJumps

/-! # Paid and unpaid measures on representatives

A paid block replaces the entire measure by one atom, possibly at
the empty representative. An unpaid extension carries the preceding
row once and adds only jumps ending at the new gap. Consecutive
expansions give `terminal_act`, hence domination on either side
of the paired kernel and the price bound `Prices.pays`.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset Real
open scoped Classical
noncomputable section

/-- Strict jumps into the last gap, starting after the initial marker. -/
def terminal (p : Code) := (behind p 1).filter (fun t ↦ t.1 = p.length)

private theorem raw_take_le (p : Code) (n : ℕ) {F : Code → ℝ} (nn : ∀ c, 0 ≤ F c) :
    raw (p.take n) F ≤ raw p F := by
  have len {i : ℕ} (hi : i ∈ cuts (p.take n)) : i ≤ n ∧ i ≤ p.length := by
    have h := mem_range.mp (mem_filter.mp hi).1
    rw [List.length_take] at h
    omega
  have sub : cuts (p.take n) ⊆ cuts p := by
    intro i hi
    obtain ⟨hn,hp⟩ := len hi
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    have h := (mem_filter.mp hi).2
    cases i with
    | zero => rfl
    | succ i => simpa [width,List.getElem?_take_of_lt (show i < n from hn)] using h
  unfold raw
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ ↦ nn (p.take i)))
  exact (sum_congr rfl fun i hi ↦ congrArg F (by
    rw [List.take_take,min_eq_left (len hi).1])).le

/-- Every nonterminal eligible jump already occurs in the preceding prefix. -/
theorem split_terminal (p : Code) (f : Index → ℝ) :
    (∑ t ∈ behind p 1, f t) =
      (∑ t ∈ behind (p.take (p.length-1)) 1, f t) + ∑ t ∈ terminal p, f t := by
  have e : behind (p.take (p.length-1)) 1 =
      (behind p 1).filter (fun t ↦ ¬ t.1 = p.length) := by
    rw [behind,jumps_take]
    ext t
    simp only [through,behind,mem_filter]
    by_cases h : t ∈ jumps p
    · have := bounds h
      simp only [h, true_and]
      omega
    simp [h]
  rw [e,add_comm,terminal,sum_filter_add_sum_filter_not]

/-- Comparing consecutive expansions keeps the predecessor exactly once.
Only the extra raw prefix, if present, is dropped. -/
theorem terminal_act {g : ℕ} {r : ℝ} (hr : SmallRoot g r) (p : Code)
    {F : Code → ℝ} (nn : ∀ c, 0 ≤ F c) :
    act (rate g) (den g r) (p.take (p.length-1)) F +
      ∑ t ∈ terminal p, single (rate g) (den g r) p t *
        act (rate g) (den g r) (before p t) F ≤ act (rate g) (den g r) p F := by
  rw [extend hr (p.take _),extend hr p,split_terminal p,add_assoc]
  refine add_le_add (raw_take_le p _ nn) (add_le_add ?_ le_rfl)
  refine le_of_eq (sum_congr rfl fun t ht ↦ ?_)
  have h := (mem_filter.mp ht).1
  rw [jumps_take] at h
  rw [single,single,label_take h,before_take h]

/-- The marked kernel dominates one ordinary extension on the right. -/
theorem terminal_right {g : ℕ} {r : ℝ} (hr : SmallRoot g r) (p q : Code) :
    paired (rate g) (den g r) p (q.take (q.length-1)) +
      ∑ t ∈ terminal q, single (rate g) (den g r) q t *
        paired (rate g) (den g r) p (before q t) ≤ paired (rate g) (den g r) p q := by
  unfold paired
  exact terminal_act hr q fun _ ↦ Wider.act_nn hr _ (fun _ ↦ Wider.interaction_nn hr _ _)

/-- The same extension on the left follows by symmetry of the paired kernel. -/
theorem terminal_left {g : ℕ} {r : ℝ} (hr : SmallRoot g r) (p q : Code) :
    paired (rate g) (den g r) (p.take (p.length-1)) q +
      ∑ t ∈ terminal p, single (rate g) (den g r) p t *
        paired (rate g) (den g r) (before p t) q ≤ paired (rate g) (den g r) p q := by
  rw [paired_flip hr p q,paired_flip hr (p.take _) q]
  refine le_trans (add_le_add le_rfl ?_) (terminal_right hr q p)
  exact (sum_congr rfl fun t _ ↦ congrArg (_ * ·) (paired_flip hr (before p t) q)).le

structure Prices (ι : Type) where
  code : ι → Code
  budget : ι → ℝ
  score : ι → ι → ℝ
  complete : ∀ i, Whole (code i)
  nn : ∀ i, 0 ≤ budget i

namespace Prices
variable {ι : Type} (b : Prices ι)

def Checked (z d : ℝ) := ∀ i j,
  b.budget i * b.budget j * exp (b.score i j) ≤ paired z d (b.code i) (b.code j)

def Assigned (p : Code) (i : ι) :=
  b.code i = [] ∨ (Whole p ∧ Wider (b.code i) p)

def atom (i j : ι) := if j = i then b.budget i else 0

/-- One ordinary step from a coherent family of prefix rows. -/
def step (z d : ℝ) (p : Code) (W : Code → ι → ℝ) (i : ι) :=
  W (p.take (p.length-1)) i + ∑ t ∈ terminal p, single z d p t * W (before p t) i

/-- A paid atom, or an ordinary extension with certified earlier measures.
The payment bound allows a separate earlier witness for every jump. -/
inductive Row (z d : ℝ) : Code → (ι → ℝ) → Prop
  | paid {p : Code} {i : ι} (h : b.Assigned p i) : Row z d p (b.atom i)
  | unpaid {p : Code} {M : ι → ℝ} (w : Index → ι → ℝ)
      (prev : Row z d (p.take (p.length-1)) M)
      (h : ∀ t ∈ terminal p, Row z d (before p t) (w t)) :
      Row z d p (fun i ↦ M i + ∑ t ∈ terminal p, single z d p t * w t i)

/-- Use the same prefix measure for all jumps with the same start. -/
theorem Row.of_step {z d : ℝ} {p : Code} {W : Code → ι → ℝ}
    (prev : b.Row z d (p.take (p.length-1)) (W (p.take (p.length-1))))
    (h : ∀ t ∈ terminal p, b.Row z d (before p t) (W (before p t))) :
    b.Row z d p (step z d p W) :=
  .unpaid (fun t ↦ W (before p t)) prev h

def charge [Fintype ι] (M N : ι → ℝ) :=
  ∑ i, ∑ j, M i * N j * exp (b.score i j)

variable {p q : Code} {g : ℕ} {r : ℝ} {b : Prices ι}

theorem empty_act (hr : SmallRoot g r) (q : Code) {F : Code → ℝ} (nn : ∀ c, 0 ≤ F c) :
    act (rate g) (den g r) [] F ≤ act (rate g) (den g r) q F := by
  have e : act (rate g) (den g r) [] F = F [] := by simp [act,width,paths]
  rw [e,extend hr]
  have h : 0 ∈ cuts q := by simp [cuts,width]
  refine le_trans (show F [] ≤ raw q F from
    single_le_sum (f := fun i ↦ F (q.take i)) (fun _ _ ↦ nn _) h) ?_
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ mul_nonneg (single_nn hr _ _)
    (Wider.act_nn hr _ nn))

theorem empty_right (hr : SmallRoot g r) (p q : Code) :
    paired (rate g) (den g r) p [] ≤ paired (rate g) (den g r) p q := by
  unfold paired
  apply empty_act hr
  exact fun _ ↦ Wider.act_nn hr p (fun _ ↦ Wider.interaction_nn hr _ _)

theorem assigned (hr : SmallRoot g r) {i j : ι} (h : b.Assigned p i) (k : b.Assigned q j) :
    paired (rate g) (den g r) (b.code i) (b.code j) ≤ paired (rate g) (den g r) p q := by
  rcases h with e|⟨hp,h⟩
  · rw [e,paired_flip hr []]
    refine le_trans ?_ (by rw [paired_flip hr p q]; exact empty_right hr _ _ :
      paired (rate g) (den g r) q [] ≤ _)
    rcases k with t|⟨hq,k⟩
    · rw [t,paired_flip hr q []]
      exact empty_right hr _ _
    exact Wider.paired_le hr k (Wider.refl []) (b.complete _) hq whole_nil whole_nil
  rcases k with t|⟨hq,k⟩
  · rw [t]
    exact (Wider.paired_le hr h (Wider.refl []) (b.complete _) hp whole_nil whole_nil).trans
      (empty_right hr _ _)
  exact Wider.paired_le hr h k (b.complete _) hp (b.complete _) hq

theorem Row.nn (hr : SmallRoot g r) {M : ι → ℝ} (h : b.Row (rate g) (den g r) p M) :
    ∀ i, 0 ≤ M i := by
  induction h with
  | paid => intro i; unfold atom; split; exact b.nn _; exact le_rfl
  | unpaid _ _ _ prev ih =>
    intro i
    exact add_nonneg (prev i) (sum_nonneg fun t ht ↦
      mul_nonneg (single_nn hr _ _) (ih t ht i))

variable [Fintype ι]

theorem charge_atom (b : Prices ι) (i j : ι) :
    b.charge (b.atom i) (b.atom j) = b.budget i * b.budget j * exp (b.score i j) := by
  simp [charge,atom,ite_mul,mul_ite]

theorem distribute (b : Prices ι) (M : ι → ℝ) (w : Index → ι → ℝ)
    (J : Finset Index) (a : Index → ℝ) :
    b.charge M (fun i ↦ ∑ t ∈ J, a t * w t i) =
      ∑ t ∈ J, a t * b.charge M (w t) := by
  simp only [charge,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

theorem distribute_left (b : Prices ι) (N : ι → ℝ) (w : Index → ι → ℝ)
    (J : Finset Index) (a : Index → ℝ) :
    b.charge (fun i ↦ ∑ t ∈ J, a t * w t i) N =
      ∑ t ∈ J, a t * b.charge (w t) N := by
  simp only [charge,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

theorem charge_add_right (b : Prices ι) (M N W : ι → ℝ) :
    b.charge M (fun i ↦ N i + W i) = b.charge M N + b.charge M W := by
  simp only [charge,mul_add,add_mul,sum_add_distrib]

theorem charge_add_left (b : Prices ι) (M N W : ι → ℝ) :
    b.charge (fun i ↦ M i + N i) W = b.charge M W + b.charge N W := by
  simp only [charge,add_mul,sum_add_distrib]

/-- Prices checked on representative pairs pay for all certified rows. -/
theorem pays (hr : SmallRoot g r) (test : b.Checked (rate g) (den g r))
    {M N : ι → ℝ} (x : b.Row (rate g) (den g r) p M) (y : b.Row (rate g) (den g r) q N) :
    b.charge M N ≤ paired (rate g) (den g r) p q := by
  induction x with
  | @paid p i h =>
    induction y with
    | @paid q j k =>
      rw [charge_atom]
      exact (test i j).trans (assigned hr h k)
    | @unpaid q _ w _ _ prev ih =>
      rw [charge_add_right,distribute]
      refine le_trans (add_le_add prev ?_) (terminal_right hr p q)
      exact sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (ih t ht) (single_nn hr _ _)
  | @unpaid p _ w _ _ prev ih =>
    rw [charge_add_left,distribute_left]
    refine le_trans (add_le_add prev ?_) (terminal_left hr p q)
    exact sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (ih t ht) (single_nn hr _ _)

end Prices
end
end Domino.Checker.Direct.Cuts.Jump
