module

public import Growth1324.Lower.Finite.Renewal.HistoryStream
public import Growth1324.Lower.Finite.Matching.DelayedPair

/-! # Occupation of gaps at a uniformly sampled mark

Count a visit before tossing the stop coin. The full expectation of a
sum over marks factors through these counts and the unconditional mark
probabilities. No independence between marks in a word is assumed.
-/
@[expose] public section
namespace Domino.Transport.Gibbs.Network
open Finset
noncomputable section

variable {N : ℕ} {ι : Type} [Fintype ι] (d : Network N ι)

/-- Truncate the recursion at n visits. With at most n marks the omitted
terminal gap can have no further positive mark probability. -/
def visits : ℕ → Gap N → Gap N → ℝ
  | 0, _, _ => 0
  | n+1, j, k => (if j = k then 1 else 0) +
      ∑ a, d.prob j a * visits n a.1.1 k

def record (f : Gap N → Draw N ι → ℝ) (j : Gap N) (w : List (Draw N ι)) :=
  ∑ i ∈ range w.length, observe f j w i

omit [Fintype ι] in
theorem record_cons (f : Gap N → Draw N ι → ℝ) (j : Gap N) (a : Draw N ι)
    (w : List (Draw N ι)) :
    record f j (a::w) = f j a + record f a.1.1 w := by
  simp only [record,List.length_cons,sum_range_succ',observe]
  rw [add_comm]

variable {d}

theorem Tests.visits_nn (h : d.Tests) (n : ℕ) (j k : Gap N) : 0 ≤ d.visits n j k := by
  induction n generalizing j with
  | zero => exact le_rfl
  | succ n ih =>
    rw [visits]
    exact add_nonneg (by split <;> norm_num)
      (sum_nonneg fun a _ ↦ mul_nonneg (h.prob_nn j a) (ih _))

theorem visit_succ (d : Network N ι) (n : ℕ) (j : Gap N) (F : Gap N → ℝ) :
    avg (d.visits (n+1) j) F =
      F j + ∑ a, d.prob j a * avg (d.visits n a.1.1) F := by
  simp only [avg,visits,add_mul,sum_add_distrib,sum_mul,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true,mul_sum,mul_assoc]
  rw [sum_comm]

/-- Each visited gap contributes its one-step expectation. -/
theorem Tests.occupation (h : d.Tests) (f : Gap N → Draw N ι → ℝ)
    (n : ℕ) (j : Gap N) (hj : j.val ≤ n) :
    ∑ w ∈ words (Draw N ι) n, d.law j w * record f j w =
      avg (d.visits n j) (fun k ↦ avg (d.prob k) (f k)) := by
  induction n generalizing j with
  | zero => simp [record,words,avg,visits]
  | succ n ih =>
    rw [sum_words,show record f j [] = 0 by simp [record],mul_zero,zero_add,visit_succ]
    conv_rhs => lhs; rw [avg]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases he : d.prob j a = 0
    · simp [law,he]
    have k : a.1.1.val < j.val := d.earlier he
    have le : a.1.1.val ≤ n := by omega
    rw [← ih _ le]
    simp only [record_cons,law,mul_add,sum_add_distrib,mul_assoc,← mul_sum,← sum_mul]
    rw [h.all_words _ _ le,one_mul]

/-- Normalize by the mean number of marks per word. -/
theorem Tests.stationary (h : d.Tests) (j : Gap N) (hm : ∃ a, 0 < d.prob j a)
    (f : Gap N → Draw N ι → ℝ) :
    (h.source j hm).stationary (fun w t ↦ observe f j w.val t) =
      avg (d.visits N j) (fun k ↦ avg (d.prob k) (f k)) / (h.source j hm).mean := by
  unfold Reverse.Words.stationary
  rw [← h.occupation f N j (Nat.le_of_lt_succ j.isLt),← path_sum]
  rfl

variable (d)

/-- The population before adding the current coin. -/
def population (j : Gap N) (μ : ℝ) (a : Gap N × Mark N ι) :=
  d.visits N j a.1 * (d.tilted a.1 a.2 / d.den a.1) / μ

def offset (a : Gap N × Mark N ι) := d.diff a.1 a.2
def pivotAt (a : Gap N × Mark N ι) := d.pivot a.1

variable {d}

theorem Tests.pop_nn (h : d.Tests) (j : Gap N) {μ : ℝ} (hμ : 0 < μ)
    (a : Gap N × Mark N ι) : 0 ≤ d.population j μ a :=
  div_nonneg (mul_nonneg (h.visits_nn _ _ _)
    (div_nonneg (raw_nonneg _ _ (d.nn _) _ _) (h.pos _).le)) hμ.le

/-- Transform the size-biased word observable into a sample of the
current mark and a rounding outcome drawn conditionally on its offset. -/
theorem Tests.integrate (h : d.Tests) (j : Gap N) (hm : ∃ a, 0 < d.prob j a)
    (f : Gap N → Draw N ι → ℝ) :
    (h.source j hm).stationary (fun w t ↦ observe f j w.val t) =
      avg (augmented (d.population j (h.source j hm).mean) d.offset)
        (fun a ↦ f a.1.1 (a.1.2,a.2)) := by
  rw [h.stationary j hm f]
  simp only [avg,Fintype.sum_prod_type,prob,augmented,population,offset,sum_div,mul_sum]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
    sum_congr rfl fun _ _ ↦ ?_
  ring

theorem Tests.pop_total (h : d.Tests) (j : Gap N) (hm : ∃ a, 0 < d.prob j a) :
    ∑ i, d.population j (h.source j hm).mean i = 1 := by
  have e := h.integrate j hm (fun _ _ ↦ 1)
  simp only [avg,mul_one,augmented_mass] at e
  rw [← e,Reverse.Words.stationary]
  have t (k : Gap N) (w : List (Draw N ι)) :
      record (fun _ _ ↦ 1) k w = (w.length : ℝ) := by
    induction w generalizing k with
    | nil => simp [record]
    | cons a w ih => rw [record_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]
  refine (div_eq_iff (h.mean_pos j hm).ne').mpr ?_
  rw [one_mul]
  refine sum_congr rfl fun w _ ↦ congrArg (_ * ·) ?_
  exact t j w.val

theorem pop_center (d : Network N ι) (j : Gap N) (μ : ℝ) (f : Gap N → ℝ) :
    avg (d.population j μ) (fun a ↦ f a.1 * response (d.offset a)) = 0 := by
  rw [avg,Fintype.sum_prod_type]
  refine sum_eq_zero fun k _ ↦ ?_
  have hh : ∑ i, d.tilted k i * response (d.diff k i) = 0 := (d.pivot_spec k).2
  calc
    _ = (d.visits N j k*f k/d.den k/μ) *
        (∑ i, d.tilted k i * response (d.diff k i)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      unfold population offset
      ring
    _ = 0 := by rw [hh,mul_zero]

end
end Domino.Transport.Gibbs.Network
