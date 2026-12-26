module

public import Growth1324.Lower.Finite.Renewal.BackwardLaw
public import Growth1324.Lower.Finite.Matching.RandomDelay

/-! # Finite backward words and elimination of the auxiliary coin -/
@[expose] public section
namespace Domino.Transport.Gibbs
open Finset
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α]

/-- Enumeration used in the proof only, with all shorter lengths included. -/
def words (α : Type) [Fintype α] : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => insert [] (univ.biUnion fun a ↦ (words α n).image (List.cons a))

theorem word_mem (n : ℕ) (w : List α) : w ∈ words α n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a w => simp [words,ih]

theorem sum_words (n : ℕ) (f : List α → ℝ) :
    ∑ w ∈ words α (n+1), f w = f [] + ∑ a, ∑ w ∈ words α n, f (a::w) := by
  have hp : Set.PairwiseDisjoint (↑(univ : Finset α))
      (fun a ↦ (words α n).image (List.cons a)) := by
    intro a _ b _ h
    refine disjoint_left.mpr fun w ha hb ↦ ?_
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,he⟩ := mem_image.mp hb
    exact h (List.cons.inj he.symm).1
  rw [words,sum_insert (by simp),sum_biUnion hp]
  congr 1
  exact sum_congr rfl fun _ _ ↦ sum_image (fun _ _ _ _ he ↦ (List.cons.inj he).2)

namespace Network
variable {N : ℕ} {ι : Type} [Fintype ι] {d : Network N ι}

/-- Summing over every word up to the gap bound includes the whole law. -/
theorem Tests.all_words (h : d.Tests) (n : ℕ) (j : Gap N) (hj : j.val ≤ n) :
    ∑ w ∈ words (Draw N ι) n, d.law j w = 1 := by
  induction n generalizing j with
  | zero =>
    have e : ∀ a, d.prob j a = 0 := by
      intro a
      by_contra hh
      have k : a.1.1.val < j.val := d.earlier hh
      omega
    simpa [words,law,e] using h.normalized j
  | succ n ih =>
    rw [sum_words,law,← h.normalized j]
    congr 1
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [law,← mul_sum]
    by_cases e : d.prob j a = 0
    · simp [e]
    have k : a.1.1.val < j.val := d.earlier e
    rw [ih _ (by omega),mul_one]

variable (d)

def physical : Gap N → List (Mark N ι) → ℝ
  | j, [] => d.R j
  | j, a::w => d.M j a * physical a.1 w

/-- Integrate out the rounding outcomes for any test of the original word.
The original marks retain both their gap and their representative. -/
theorem forget (n : ℕ) (j : Gap N) (f : List (Mark N ι) → ℝ) :
    ∑ w ∈ words (Draw N ι) n, d.reference j w * f (w.map Prod.fst) =
      ∑ w ∈ words (Mark N ι) n, d.physical j w * f w := by
  induction n generalizing j f with
  | zero => simp [words,reference,physical]
  | succ n ih =>
    rw [sum_words,sum_words,reference,physical,List.map_nil,Fintype.sum_prod_type]
    congr 1
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [reference,physical,List.map_cons,mul_assoc,← mul_sum,ref]
    simp_rw [ih a.1 (fun w ↦ f (a::w))]
    rw [← sum_mul,Coin.mass,one_mul]

abbrev Path (N : ℕ) (ι : Type) [Fintype ι] := ↥(words (Draw N ι) N)

theorem path_sum (f : List (Draw N ι) → ℝ) :
    ∑ w : Path N ι, f w.val = ∑ w ∈ words (Draw N ι) N, f w := by
  rw [sum_coe_sort]

variable {d}

theorem Tests.mean_pos (h : d.Tests) (j : Gap N) (hm : ∃ a, 0 < d.prob j a) :
    0 < ∑ w : Path N ι, d.law j w.val * (w.val.length : ℝ) := by
  obtain ⟨a,ha⟩ := hm
  have k : a.1.1.val < j.val := d.earlier ha.ne'
  have hj := j.isLt
  have he : N-1+1 = N := by omega
  rw [path_sum (fun w ↦ d.law j w * (w.length : ℝ))]
  conv_rhs => lhs; arg 2; rw [← he]
  rw [sum_words, List.length_nil,Nat.cast_zero,mul_zero,zero_add]
  have pos (b : Draw N ι) (w : List (Draw N ι)) : 0 ≤
      d.law j (b::w) * ((b::w).length : ℝ) := mul_nonneg (h.law_nn _ _) (by positivity)
  refine sum_pos' (fun b _ ↦ sum_nonneg (fun w _ ↦ pos b w)) ⟨a,mem_univ _,?_⟩
  have g : ∑ w ∈ words (Draw N ι) (N-1), d.law j (a::w) = d.prob j a := by
    simp only [law,← mul_sum]
    rw [h.all_words _ _ (by omega),mul_one]
  refine lt_of_lt_of_le (ha.trans_eq g.symm) (sum_le_sum fun w _ ↦ ?_)
  exact le_mul_of_one_le_right (h.law_nn _ _) (by simp)

/-- A law to which stationary sampling after a random delay applies. -/
def Tests.source (h : d.Tests) (j : Gap N) (hm : ∃ a, 0 < d.prob j a) :
    Reverse.Words (Path N ι) where
  p w := d.law j w.val
  nn w := h.law_nn j w.val
  total := (path_sum (d.law j)).trans (h.all_words N j (Nat.le_of_lt_succ j.isLt))
  len w := w.val.length
  cap := N
  bound w := (word_mem _ _).mp w.property
  positive := h.mean_pos j hm

end Network
end
end Domino.Transport.Gibbs
