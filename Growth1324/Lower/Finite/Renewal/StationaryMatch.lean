module

public import Growth1324.Lower.Finite.Renewal.GapVisits

/-! # Cost of a stationary reversed match

Select a position from each of two independent size-biased words.
The finite transport certificate pays the full two-coordinate score
less the log density for this pair, including all class randomness.
-/
@[expose] public section
namespace Domino.Transport.Gibbs.Network
open Finset Real
noncomputable section

abbrev Label (N : ℕ) (ι : Type) := Gap N × Mark N ι
abbrev Event (N : ℕ) (ι : Type) := Label N ι × Bool

variable {N : ℕ} {ι : Type} [Fintype ι] {d : Network N ι}

def readAt (j : Gap N) (w : List (Draw N ι)) (t : ℕ) (f : Event N ι → ℝ) :=
  observe (fun k a ↦ f ((k,a.1),a.2)) j w t

def matchAt (j : Gap N) (F : Event N ι → Event N ι → ℝ)
    (w : Path N ι) (t : ℕ) (v : Path N ι) (u : ℕ) :=
  readAt j w.val t fun e ↦ readAt j v.val u (F e)

def gain (d : Network N ι) (x y : Label N ι → ℝ) (c : ℝ) (a b : Event N ι) :=
  let r := density (rounded d.offset) c a b
  r * (x a.1*x b.1 + y a.1*y b.1 - log r)

omit [Fintype ι] in
theorem select (j : Gap N) (w : List (Draw N ι)) (t : ℕ) (ht : t < w.length) :
    ∃ e, ∀ f, readAt j w t f = f e := by
  induction w generalizing j t with
  | nil => simp at ht
  | cons a w ih =>
    cases t with
    | zero => exact ⟨((j,a.1),a.2),fun _ ↦ rfl⟩
    | succ t => exact ih _ _ (Nat.lt_of_succ_lt_succ ht)

variable (h : d.Tests) (j : Gap N) (hm : ∃ a, 0 < d.prob j a)

theorem Tests.target (F : Event N ι → Event N ι → ℝ) :
    (h.source j hm).target (matchAt j F) =
      twice (augmented (d.population j (h.source j hm).mean) d.offset) F := by
  let w := h.source j hm
  let p := augmented (d.population j w.mean) d.offset
  have eq : (h.source j hm).stationary (fun a t ↦ readAt j a.val t (fun e ↦ avg p (F e))) =
      twice p F := h.integrate j hm (fun k a ↦ avg p (F ((k,a.1),a.2)))
  change w.target (matchAt j F) = twice p F
  rw [← eq,Reverse.Words.target]
  unfold Reverse.Words.stationary
  refine congrArg (· / w.mean) (sum_congr rfl fun a _ ↦ congrArg (w.p a * ·)
    (sum_congr rfl fun t ht ↦ ?_))
  obtain ⟨e,he⟩ := select j a.val t (mem_range.mp ht)
  simp only [matchAt,he]
  exact h.integrate j hm (fun k b ↦ F e ((k,b.1),b.2))

theorem Tests.expense_eq :
    (∑ w : Path N ι, d.law j w.val * d.expense j w.val) / (h.source j hm).mean =
      avg (d.population j (h.source j hm).mean) (fun a ↦ reward (d.offset a)) := by
  have e := h.integrate j hm d.cost
  have g (k : Gap N) (w : List (Draw N ι)) : record d.cost k w = d.expense k w := by
    induction w generalizing k with
    | nil => simp [record,expense]
    | cons a w ih => rw [record_cons,expense,ih]
  have er : ∀ (w : Path N ι),
      (∑ i ∈ range ((h.source j hm).len w), observe d.cost j w.val i) =
        d.expense j w.val := fun w ↦ g j w.val
  rw [split_draw] at e
  unfold Reverse.Words.stationary at e
  simp only [er,avg,cost,← sum_mul,Coin.mass,one_mul] at e
  exact e

theorem gain_eq (d : Network N ι) (x y : Label N ι → ℝ) (c : ℝ) (p : Event N ι → ℝ) :
    twice p (d.gain x y c) = payoff p (rounded d.offset) (lift x) (lift y) c := by
  simp only [gain,payoff,income,entropy,twice,avg,mul_sub,sum_sub_distrib,lift]

/-- One common multiplier pays twice the expected word expense per mark. -/
theorem Tests.stationary_gain (x y : Label N ι → ℝ)
    (hx : ∀ a, project (x a) (y a) = d.X a.1 a.2) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 16/15 ∧
      2*((∑ w : Path N ι, d.law j w.val * d.expense j w.val) / (h.source j hm).mean) ≤
        (h.source j hm).target (matchAt j (d.gain x y c)) := by
  let μ := (h.source j hm).mean
  have hn := h.pop_nn j (show 0 < μ from h.mean_pos j hm)
  have b (a : Label N ι) : project (x a) (y a) ∈ scores := hx a ▸ d.bounds a.1 a.2
  have s (a : Label N ι) : d.pivotAt a ∈ scores := (d.pivot_spec _).1
  have e (a : Label N ι) : project (x a) (y a) = d.offset a + d.pivotAt a := by
    rw [hx,offset,diff,pivotAt,sub_add_cancel]
  have cm := d.pop_center j μ (fun _ ↦ 1)
  simp only [one_mul] at cm
  obtain ⟨c,hc,hu,hg⟩ := rounded_payoff _ _ hn (h.pop_total j hm) b s e cm
    (d.pop_center j μ d.pivot)
  refine ⟨c,hc,hu,?_⟩
  rw [h.expense_eq j hm,h.target j hm,d.gain_eq]
  exact hg

private theorem bounded (F : Event N ι → Event N ι → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a b, |F a b| ≤ M := by
  refine ⟨∑ a, ∑ b, |F a b|,sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ abs_nonneg _)),
    fun a b ↦ ?_⟩
  exact (single_le_sum (f := fun b ↦ |F a b|) (fun _ _ ↦ abs_nonneg _) (mem_univ b)).trans
    (single_le_sum (f := fun c ↦ ∑ b, |F c b|)
      (fun _ _ ↦ sum_nonneg (fun _ _ ↦ abs_nonneg _)) (mem_univ a))

/-- Uniform finite-window guarantee for two independent delayed streams.
The multiplier and bound are fixed before choosing the window lengths. -/
theorem Tests.window_gain (x y : Label N ι → ℝ)
    (hx : ∀ a, project (x a) (y a) = d.X a.1 a.2) :
    ∃ c M : ℝ, 0 ≤ c ∧ c < 16/15 ∧ 0 ≤ M ∧
      ∀ (m k : ℕ) (r : ℝ), 0 < r →
        (((h.source j hm).cap+k:ℕ):ℝ) + r ≤ m*(h.source j hm).mean →
        k*(2*((∑ w : Path N ι, d.law j w.val * d.expense j w.val) / (h.source j hm).mean)) -
          k*(2*(M*(m*(h.source j hm).variance/r^2))) ≤
            (h.source j hm).window (matchAt j (d.gain x y c)) m k := by
  obtain ⟨c,hc,hu,he⟩ := h.stationary_gain j hm x y hx
  obtain ⟨M,hM,hf⟩ := bounded (d.gain x y c)
  refine ⟨c,M,hc,hu,hM,?_⟩
  intro m k r hr gap
  let w := h.source j hm
  have lim (a : Path N ι) (t : ℕ) (ht : t < w.len a) (b : Path N ι) (u : ℕ)
      (hu : u < w.len b) : |matchAt j (d.gain x y c) a t b u| ≤ M := by
    obtain ⟨e,pe⟩ := select j a.val t ht
    obtain ⟨f,pf⟩ := select j b.val u hu
    rw [matchAt,pe,pf]
    exact hf e f
  have g := (abs_le.mp (w.window_error hM lim m k r hr gap)).1
  unfold w at g
  linarith only [g,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

end
end Domino.Transport.Gibbs.Network
