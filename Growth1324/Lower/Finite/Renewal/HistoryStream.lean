module

public import Growth1324.Lower.Finite.Renewal.WordLaw
public import Growth1324.Lower.Finite.Matching.ReversePairing

/-! # Backward histories as a reverse-pairing stream

Record each previous gap, mark and coin in full. After stopping the
zero observation maintains centering at every further position.
-/
@[expose] public section
namespace Domino.Transport.Gibbs.Network
open Finset
noncomputable section

variable {N : ℕ} {ι : Type} [Fintype ι] {d : Network N ι}

def observe (f : Gap N → Draw N ι → ℝ) : Gap N → List (Draw N ι) → ℕ → ℝ
  | _, [], _ => 0
  | j, a :: _, 0 => f j a
  | _, a :: w, i+1 => observe f a.1.1 w i

def code (w : List (Draw N ι)) : ℕ :=
  (Countable.exists_injective_nat (List (Draw N ι))).choose w

theorem code_injective : Function.Injective (code (N := N) (ι := ι)) :=
  (Countable.exists_injective_nat (List (Draw N ι))).choose_spec

omit [Fintype ι] in
theorem observe_take (f : Gap N → Draw N ι → ℝ) (j : Gap N) (w : List (Draw N ι)) (k : ℕ) :
    observe f j (w.take (k+1)) k = observe f j w k := by
  induction w generalizing j k with
  | nil => simp [observe]
  | cons a w ih =>
    cases k
    · simp [observe]
    · simp [observe,ih]

theorem Tests.cancel (h : d.Tests) {f : Gap N → Draw N ι → ℝ}
    (hf : ∀ j, avg (d.prob j) (f j) = 0) (j : Gap N) (n : ℕ) (hj : j.val ≤ n)
    (k : ℕ) (g : List (Draw N ι) → ℝ) :
    ∑ w ∈ words (Draw N ι) n, d.law j w * (observe f j w k * g (w.take k)) = 0 := by
  induction n generalizing j k g with
  | zero => simp [words,observe]
  | succ n ih =>
    rw [sum_words,observe,zero_mul,mul_zero,zero_add]
    cases k with
    | zero =>
      have e : (∑ a, d.prob j a * f j a) * g [] = 0 := by rw [← avg,hf,zero_mul]
      rw [← e,sum_mul]
      refine sum_congr rfl fun a _ ↦ ?_
      have u : ∑ w ∈ words (Draw N ι) n, d.law j (a::w) = d.prob j a := by
        simp only [law,← mul_sum]
        by_cases p : d.prob j a = 0
        · simp [p]
        have ha : a.1.1.val < j.val := d.earlier p
        rw [h.all_words _ _ (by omega),mul_one]
      simp only [observe,List.take_zero,← sum_mul,u,mul_assoc]
    | succ k =>
      refine sum_eq_zero fun a _ ↦ ?_
      simp only [observe,law,List.take_succ_cons,mul_assoc,← mul_sum]
      by_cases p : d.prob j a = 0
      · simp [p]
      have ha : a.1.1.val < j.val := d.earlier p
      rw [ih a.1.1 (by omega) k (fun w ↦ g (a::w)),mul_zero]

theorem within (d : Network N ι) (j : Gap N) (w : List (Draw N ι)) (i : ℕ) :
    observe d.U j w i ∈ box := by
  induction w generalizing j i with
  | nil => norm_num [observe,box]
  | cons a w ih =>
    cases i with
    | zero => exact Grid.bounds _
    | succ i => exact ih _ _

/-- Prefix codes determine every earlier class. No mixing or Markov
assumption enters the single-word conditional-mean calculation. -/
def Tests.stream (h : d.Tests) (j : Gap N) (k : ℕ) : Reverse.Stream (Path N ι) k where
  mass w := d.law j w.val
  nonneg w := h.law_nn j w.val
  total := (path_sum (d.law j)).trans (h.all_words N j (Nat.le_of_lt_succ j.isLt))
  past i w := code (w.val.take i)
  refine := by
    intro a b x y hab he
    have e := congrArg (List.take a) (code_injective he)
    rw [List.take_take,List.take_take,min_eq_left hab] at e
    exact congrArg code e
  draw i w := observe d.U j w.val i
  visible := by
    intro i x y _ he
    have e := congrArg (fun w ↦ observe d.U j w i) (code_injective he)
    simpa only [observe_take] using e
  bounds i _ w := within d j w.val i
  center := by
    intro i _ b
    have t := h.cancel d.centered j N (Nat.le_of_lt_succ j.isLt) i
      (fun w ↦ if code w = b then 1 else 0)
    rw [← path_sum] at t
    simpa [sum_filter] using t

end
end Domino.Transport.Gibbs.Network
