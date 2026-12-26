module

public import Growth1324.Lower.Finite.Renewal.IndependentWords

/-! # A single stationary law for a mixed unit

Normalize the expected visit counts once, after mixture and pairing.
The same correlation multiplier applies to labels from every piece.
-/
@[expose] public section
namespace Domino.Transport.Batch
open Finset Real
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] (w : Batch α ι)

def mean := ∑ a, w.p a * ((w.word a).length : ℝ)
def amount (i : ι) := w.flux i / w.mean
def expense (a : α) := traceSum (fun i ↦ reward (w.z i.1)) (w.word a)

def source (hm : 0 < w.mean) : Reverse.Words α where
  p := w.p
  nn := w.nonneg
  total := w.norm
  len a := (w.word a).length
  cap := ∑ a, (w.word a).length
  bound a := single_le_sum (f := fun x ↦ (w.word x).length)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ a)
  positive := hm

def pairAt (F : ι × Bool → ι × Bool → ℝ) (a : α) (i : ℕ) (b : α) (j : ℕ) :=
  onMark (fun x ↦ onMark (F x) (w.word b) j) (w.word a) i

def gain (x y : ι → ℝ) (c : ℝ) (i j : ι × Bool) :=
  let r := density (rounded w.z) c i j
  r * (x i.1 * x j.1 + y i.1 * y j.1 - log r)

omit [Fintype ι] in
theorem trace_range (u : List ι) (F : ι → ℝ) :
    (∑ i ∈ range u.length, onMark F u i) = traceSum F u := by
  induction u with
  | nil => simp [traceSum]
  | cons a u ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [onMark,List.getElem?_cons_succ,List.getElem?_cons_zero] at ih ⊢
    rw [ih,add_comm]
    simp [traceSum]

theorem amount_avg (F : ι → ℝ) :
    avg w.amount F = avg w.flux F / w.mean := by
  simp only [amount,avg,sum_div,div_mul_eq_mul_div]

theorem amount_sum (hm : 0 < w.mean) : ∑ i, w.amount i = 1 := by
  have e := w.visit (fun _ ↦ 1)
  have l (u : List (ι × Bool)) : traceSum (fun _ ↦ 1) u = (u.length : ℝ) := by
    simp [traceSum]
  simp only [l,avg,mul_one,augmented_mass] at e
  rw [show (∑ i, w.amount i) = (∑ i, w.flux i) / w.mean from (sum_div ..).symm,
    ← e]
  exact div_self hm.ne'

theorem average (F : ι × Bool → ℝ) :
    avg (augmented w.amount w.z) F = avg w.p (fun a ↦ traceSum F (w.word a)) / w.mean := by
  rw [w.visit,split_draw,split_draw,w.amount_avg]

theorem expense_eq : avg w.p w.expense / w.mean = avg w.amount (fun i ↦ reward (w.z i)) := by
  unfold expense
  rw [← w.average (fun i ↦ reward (w.z i.1)),split_draw]
  simp only [avg,← sum_mul,Coin.mass,one_mul]

variable {w} (hm : 0 < w.mean)
include hm

theorem stationary (F : ι × Bool → ℝ) :
    (w.source hm).stationary (fun a t ↦ onMark F (w.word a) t) =
      avg (augmented w.amount w.z) F := by
  rw [w.average,Reverse.Words.stationary]
  change (∑ a, w.p a * ∑ t ∈ range (w.word a).length, onMark F (w.word a) t) / w.mean = _
  simp only [trace_range,avg]

theorem target (F : ι × Bool → ι × Bool → ℝ) :
    (w.source hm).target (w.pairAt F) = twice (augmented w.amount w.z) F := by
  rw [twice,← stationary hm,Reverse.Words.target]
  apply congrArg ((w.source hm).stationary)
  funext a i
  unfold pairAt onMark
  cases (w.word a)[i]? with
  | none => simp [Reverse.Words.stationary]
  | some j => exact stationary hm (F j)

theorem stationary_gain (x y : ι → ℝ) (hx : ∀ i, project (x i) (y i) ∈ scores)
    (e : ∀ i, project (x i) (y i) = w.z i + w.s i) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 16/15 ∧
      2 * (avg w.p w.expense / w.mean) ≤ (w.source hm).target (w.pairAt (w.gain x y c)) := by
  have hn (i : ι) : 0 ≤ w.amount i := div_nonneg (w.nn _) hm.le
  have m : avg w.amount (fun i ↦ response (w.z i)) = 0 := by
    rw [w.amount_avg,w.centered,zero_div]
  have o : avg w.amount (fun i ↦ w.s i * response (w.z i)) = 0 := by
    rw [w.amount_avg,w.orth,zero_div]
  obtain ⟨c,hc,hu,hg⟩ := rounded_payoff _ _ hn (w.amount_sum hm) hx w.site e m o
  refine ⟨c,hc,hu,?_⟩
  rw [w.expense_eq,target hm]
  refine hg.trans_eq ?_
  simp only [gain,payoff,income,entropy,twice,avg,mul_sub,sum_sub_distrib,lift]

theorem window_gain (x y : ι → ℝ) (hx : ∀ i, project (x i) (y i) ∈ scores)
    (e : ∀ i, project (x i) (y i) = w.z i + w.s i) :
    ∃ c M : ℝ, 0 ≤ c ∧ c < 16/15 ∧ 0 ≤ M ∧
      ∀ (m k : ℕ) (r : ℝ), 0 < r → (((w.source hm).cap+k:ℕ):ℝ) + r ≤ m*w.mean →
        k*(2*(avg w.p w.expense / w.mean)) -
          k*(2*(M*(m*(w.source hm).variance/r^2))) ≤
            (w.source hm).window (w.pairAt (w.gain x y c)) m k := by
  obtain ⟨c,hc,hu,hg⟩ := stationary_gain hm x y hx e
  let F := w.gain x y c
  let M := ∑ i, ∑ j, |F i j|
  have hM : 0 ≤ M := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have h (i j : ι × Bool) : |F i j| ≤ M :=
    (single_le_sum (f := fun b ↦ |F i b|) (fun _ _ ↦ abs_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun a ↦ ∑ b, |F a b|)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ i))
  refine ⟨c,M,hc,hu,hM,?_⟩
  intro m k r hr gap
  have hb (a : α) (i : ℕ) (_ : i < (w.source hm).len a) (b : α) (j : ℕ)
      (_ : j < (w.source hm).len b) : |w.pairAt F a i b j| ≤ M := by
    unfold pairAt onMark
    cases (w.word a)[i]? <;> cases (w.word b)[j]? <;> simp only [abs_zero]
    all_goals first | exact hM | exact h _ _
  have le := (abs_le.mp ((w.source hm).window_error hM hb m k r hr gap)).1
  have kge := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg k)
  unfold F at le
  linarith only [le,kge]

end
end Domino.Transport.Batch
