module

public import Growth1324.Lower.Finite.Prefixes.Assignment

/-! # Computing the same signed debit by shorter prefix bills

Cut zero carries the empty mark and starts its continuation at position
one. At every positive cut the continuation starts at the cut itself.
Nothing in the expansion requires a bill to be nonnegative.
-/
@[expose] public section
namespace Domino.Motif
open Finset Forest Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open scoped Classical
noncomputable section

namespace PrefixBills
variable {g : ℕ} {r : ℝ} (hr : SmallRoot g r) (w : Code → ℝ)

/-- Signed masses propagated along ordinary suffix paths. -/
def total (z d : ℝ) (p : Code) :=
  ∑ i ∈ range (p.length+1), w (p.take i) * run z d (Jump.suffix p (max 1 i))

private theorem through (p : Code) (i : ℕ) :
    behind p (max 1 i) = (behind p 1).filter (fun t ↦ i ≤ fromGap t) := by
  ext t
  simp only [behind,mem_filter,max_le_iff,and_assoc]

include hr in
theorem expand (p : Code) :
    total w (Cuts.rate g) (den g r) p =
      (∑ i ∈ range (p.length+1), w (p.take i)) +
      ∑ t ∈ behind p 1, single (Cuts.rate g) (den g r) p t *
        total w (Cuts.rate g) (den g r) (Jump.before p t) := by
  unfold total
  simp only [suffix_run hr p,through,sum_filter,mul_add,mul_one,mul_sum,sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun t ht ↦ ?_
  have lt := (from_lt (mem_filter.mp ht).1).trans_le (bounds (mem_filter.mp ht).1).2.1
  rw [Jump.before,List.length_take,min_eq_left lt.le]
  simp only [mul_ite,mul_zero,← sum_filter]
  have e : (range (p.length+1)).filter (fun i ↦ i ≤ fromGap t) = range (fromGap t+1) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    omega
  rw [e]
  refine sum_congr rfl fun i hi ↦ ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [List.take_take,min_eq_left le,mul_left_comm]

include hr in
theorem extend {p : Code} (len : 0 < p.length) :
    total w (Cuts.rate g) (den g r) p =
      w p + (total w (Cuts.rate g) (den g r) (p.take (p.length-1)) +
      ∑ t ∈ terminal p, single (Cuts.rate g) (den g r) p t *
        total w (Cuts.rate g) (den g r) (Jump.before p t)) := by
  rw [expand hr w p,expand hr w (p.take _),split_terminal p,sum_range_succ,List.take_length,
    List.length_take,min_eq_left (Nat.sub_le ..),Nat.sub_add_cancel len]
  have a : (∑ i ∈ range p.length, w ((p.take (p.length-1)).take i)) =
      ∑ i ∈ range p.length, w (p.take i) := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    rw [List.take_take,min_eq_left (by omega)]
  rw [a,add_comm _ (w p),add_assoc,add_assoc]
  congr 3
  refine sum_congr rfl fun t ht ↦ ?_
  have k := (mem_filter.mp ht).1
  rw [jumps_take] at k
  rw [single,single,label_take k,before_take k]

end PrefixBills
namespace Assignment
variable {κ : Type} [Fintype κ] {B : Prices κ} {m : Menu}
    (A : Assignment m B) (w : κ → ℝ) {g : ℕ} {r : ℝ} (hr : SmallRoot g r)

def gross (z d : ℝ) (p : Code) := ∑ i, A.table z d p i * w i

def weight (z d : ℝ) (p : Code) :=
  if p = [] then A.start w else A.debit z d w p

theorem gross_paid {p : Code} {i : κ} (h : A.pick p = some i) (z d : ℝ) :
    A.gross w z d p = B.budget i * w i := by
  simp [gross,A.equation z d p,update,h,Prices.atom,ite_mul]

theorem seed_value : A.start w = B.budget A.seed * w A.seed := by
  simp [start,Prices.atom,ite_mul]

theorem gross_step (z d : ℝ) {p : Code} (h : 1 < p.length) :
    A.gross w z d p = A.debit z d w p +
      (A.gross w z d (p.take (p.length-1)) +
        ∑ t ∈ terminal p, single z d p t * A.gross w z d (Jump.before p t)) := by
  simp only [debit,ite_eq_right h.ne',sub_mul,sum_sub_distrib,gross,Prices.step,add_mul,
    sum_mul,sum_add_distrib]
  symm
  rw [sub_add_eq_add_sub,sub_eq_iff_eq_add]
  congr 2
  conv_rhs => rw [sum_comm]
  simp only [mul_sum,mul_assoc]

include hr in
theorem propagated (p : Code) (h : 0 < p.length) :
    A.gross w (Cuts.rate g) (den g r) p =
      PrefixBills.total (A.weight w (Cuts.rate g) (den g r)) (Cuts.rate g) (den g r) p := by
  induction p using WellFounded.induction (measure (fun q : Code ↦ q.length)).wf with
  | h p ih =>
    have ne : p ≠ [] := List.ne_nil_of_length_pos h
    rw [PrefixBills.extend hr _ h,weight,ite_eq_right ne]
    rcases (show 1 ≤ p.length from h).eq_or_lt with one|many
    · have nil : p.take (p.length-1) = [] := by simp [← one]
      have e : terminal p = ∅ := by
        apply eq_empty_of_forall_notMem
        intro t ht
        obtain ⟨ht,eq⟩ := mem_filter.mp ht
        obtain ⟨ht,le⟩ := mem_filter.mp ht
        have := from_lt ht
        omega
      rw [nil,e,sum_empty,add_zero,debit,ite_eq_left one.symm]
      simp [PrefixBills.total,weight,Jump.suffix,part,clip,run,Cuts.paths,gross]
    rw [A.gross_step w _ _ many]
    congr 2
    · apply ih
      · change (p.take _).length < p.length
        rw [List.length_take]; omega
      · rw [List.length_take]; omega
    refine sum_congr rfl fun t ht ↦ ?_
    obtain ⟨ht,_⟩ := mem_filter.mp ht
    obtain ⟨ht,le⟩ := mem_filter.mp ht
    rw [ih _ (shorter ht).2 (by rw [Jump.before,List.length_take]; omega)]

/-- For nonempty `p`, the empty mark and just the strictly shorter paid prefixes.
The empty and singleton terms share a continuation but remain distinct. -/
def prior (p : Code) :=
  (range p.length).filter fun k ↦ k = 0 ∨ A.pick (p.take k) ≠ none

omit [Fintype κ] in
theorem prior_whole {p : Code} {k : ℕ} (h : k ∈ A.prior p) (hk : k ≠ 0) :
    k < p.length ∧ Whole (p.take k) ∧
    ∃ f ∈ m.labels, f ≠ .nil ∧ Context.code f = p.take k := by
  obtain ⟨lt,paid⟩ := mem_filter.mp h
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp (paid.resolve_left hk)
  obtain ⟨f,hf,ne,he⟩ := (A.valid hi).2
  exact ⟨mem_range.mp lt,he ▸ Context.code_whole f,f,hf,ne,he⟩

include hr in
/-- Exact signed subtraction in the payment rule. The sum can contain
negative entries and requires no sign hypothesis on any individual bill. -/
theorem prefix_bill {p : Code} {i : κ} (pick : A.pick p = some i) :
    A.debit (Cuts.rate g) (den g r) w p = B.budget i * w i -
      ∑ k ∈ A.prior p, A.weight w (Cuts.rate g) (den g r) (p.take k) *
        run (Cuts.rate g) (den g r) (Jump.suffix p (max 1 k)) := by
  have h : 0 < p.length := by
    obtain ⟨f,_,ne,rfl⟩ := (A.valid pick).2
    rw [Context.code_length]
    cases f <;> simp_all only [nodes,ne_eq,not_true_eq_false,Nat.succ_pos]
  have a := A.propagated w hr p h
  have e : Jump.suffix p (max 1 p.length) = [] := by
    rw [max_eq_right h,Jump.suffix,part,Nat.sub_self,List.take_zero,clip]
  have u : run (Cuts.rate g) (den g r) [] = 1 := by simp [run,Cuts.paths]
  rw [A.gross_paid w pick,PrefixBills.total,sum_range_succ,List.take_length,e,u,mul_one,
    weight,ite_eq_right (List.ne_nil_of_length_pos h)] at a
  rw [eq_sub_iff_add_eq,a,add_comm]
  congr 1
  refine sum_subset (filter_subset _ _) fun k hk no ↦ ?_
  have skip : k ≠ 0 ∧ A.pick (p.take k) = none := by
    simpa [prior,hk] using no
  rw [mem_range] at hk
  have l : 0 < (p.take k).length := by rw [List.length_take]; omega
  rw [weight,ite_eq_right (List.ne_nil_of_length_pos l),A.debit_zero _ _ _ l skip.2,zero_mul]

end Assignment

end
end Domino.Motif
