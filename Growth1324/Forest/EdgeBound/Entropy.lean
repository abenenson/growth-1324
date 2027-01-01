module

public import Growth1324.Forest.EdgeBound.Paths

@[expose] public section

/-!
# Entropy from finite continuations

Only positive entries need a positive continuation count. Equality of
the two word marginals supplies one more edge at each reached word.
-/

noncomputable section
namespace Growth1324.Forest.EdgeBound
open Trace ReflectedEdge Real Finset
open scoped Classical

variable {t G : ℕ} {R : Finset Bits} {A : Finset (Bits × Bits)}
  {mass : ↥R → ↥A → ℝ} {r : ↥R} {o : ↥A}

theorem reached (h : EdgeLaw t G R A mass) (ho : 0 < mass r o) :
    ∃ s : ↥R, ∃ b : ↥A, s.val = o.val.1 ∧ 0 < mass s b := by
  have pos : 0 < ∑ s, ∑ b : ↥A, if b.val.1 = o.val.1 then mass s b else 0 := by
    refine sum_pos' (fun s _ => sum_nonneg fun b _ => ?_) ⟨r, mem_univ _, ?_⟩
    · split
      · exact h.nonneg s b
      · exact le_rfl
    · refine sum_pos' (fun b _ => ?_) ⟨o, mem_univ _, by simpa using ho⟩
      split
      · exact h.nonneg r b
      · exact le_rfl
  rw [← h.marginal] at pos
  by_contra hn
  apply pos.not_ge
  refine sum_nonpos fun s _ => sum_nonpos fun b _ => ?_
  split
  next e => exact le_of_not_gt fun hb => hn ⟨s,b,e,hb⟩
  · exact le_rfl

theorem Z_pos (h : EdgeLaw t G R A mass) (ho : 0 < mass r o) (j : ℕ) :
    0 < Z t A j r.val := by
  induction j generalizing r o with
  | zero => simp [Z]
  | succ j ih =>
    obtain ⟨s,b,e,hb⟩ := reached h ho
    rw [Z_succ]
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨o, mem_univ _, ?_⟩
    rw [ite_eq_left (show legal t A r.val o from h.support r o ho), ← e]
    exact ih hb

def weight (t : ℕ) (A : Finset (Bits × Bits)) (j : ℕ) (u : Bits) (b : ↥A) : ℝ :=
  ((if legal t A u b then Z t A j b.val.1 else 0 : ℕ) : ℝ) / Z t A (j+1) u

theorem weight_sum (t : ℕ) (A : Finset (Bits × Bits)) (j : ℕ) (u : Bits) :
    ∑ b, weight t A j u b ≤ 1 := by
  unfold weight
  simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, ← Z_succ]
  rw [← div_eq_mul_inv]
  exact div_self_le_one _

theorem weight_support (h : EdgeLaw t G R A mass) (ho : 0 < mass r o) (j : ℕ) :
    0 < weight t A j r.val o ∧
    -log (weight t A j r.val o) = log (Z t A (j+1) r.val) - log (Z t A j o.val.1) := by
  obtain ⟨s,b,e,hb⟩ := reached h ho
  have num : 0 < (Z t A j o.val.1 : ℝ) := by rw [← e]; exact Nat.cast_pos.mpr (Z_pos h hb j)
  have den : 0 < (Z t A (j+1) r.val : ℝ) := Nat.cast_pos.mpr (Z_pos h ho _)
  rw [weight, ite_eq_left (show legal t A r.val o from h.support r o ho)]
  exact ⟨div_pos num den, by rw [log_div num.ne' den.ne', neg_sub]⟩

def potential (t : ℕ) (mass : ↥R → ↥A → ℝ) (j : ℕ) : ℝ :=
  ∑ s, ∑ b, mass s b * log (Z t A j s.val)

theorem step (h : EdgeLaw t G R A mass) (j : ℕ) :
    Entropy.cond mass + potential t mass j ≤ potential t mass (j+1) := by
  rw [potential, h.expectation (fun u => log (Z t A j u)), potential, Entropy.cond,
    ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have cross := Entropy.row_le_cross (h.nonneg s)
    (fun b => show 0 ≤ weight t A j s.val b by unfold weight; positivity)
    (weight_sum t A j s.val) (fun _ hb => (weight_support h hb j).1)
  refine (add_le_add cross le_rfl).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rcases (h.nonneg s b).eq_or_lt with z | pos
  · simp [← z]
  · rw [(weight_support h pos j).2, ← mul_add, sub_add_cancel]

theorem accumulated (h : EdgeLaw t G R A mass) (j : ℕ) :
    j * Entropy.cond mass ≤ potential t mass j := by
  induction j with
  | zero => simp [potential, Z]
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    exact (add_le_add le_rfl ih).trans (step h j)

theorem potential_le (h : EdgeLaw t G R A mass) (j : ℕ) :
    potential t mass j ≤ (j+1 : ℝ) * (t * log Strip.L) := by
  let c := (j+1 : ℝ) * (t * log Strip.L)
  calc
    _ ≤ ∑ s, ∑ b, mass s b * c := by
      refine sum_le_sum fun s _ => sum_le_sum fun b _ => ?_
      rcases (h.nonneg s b).eq_or_lt with z | pos
      · simp [← z]
      have valid := h.support s b pos
      have cell : Plot.Cell t s.val := ⟨valid.1.2.1, valid.2.2.1⟩
      have upper := log_le_log (Nat.cast_pos.mpr (Z_pos h pos j)) (Z_le t A j cell)
      rw [log_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc] at upper
      exact mul_le_mul_of_nonneg_left upper pos.le
    _ = c := by simp only [← sum_mul, h.total, one_mul]

/-- Any literal law satisfies this bound, independently of its auxiliary count. -/
theorem cond_le (h : EdgeLaw t G R A mass) : Entropy.cond mass ≤ t * log Strip.L := by
  by_contra! bad
  obtain ⟨j, hj⟩ := exists_nat_gt (t * log Strip.L / (Entropy.cond mass - t * log Strip.L))
  have large := (div_lt_iff₀ (sub_pos.mpr bad)).mp hj
  have bound := (accumulated h j).trans (potential_le h j)
  linarith only [large, bound]

/-- For a legal join with the same law on both forests,
the conditional entropy of the second forest and join given the first
forest is at most the number of vertices per forest times `log Strip.L`. -/
theorem cond_le_of_equal_marginals
    (nonneg : ∀ r o, 0 ≤ mass r o)
    (total : ∑ r, ∑ o, mass r o = 1)
    (support : ∀ r o, 0 < mass r o → LegalPair t ⟨r.val, o.val.1, o.val.2⟩)
    (marginals : ∀ F : Bits → ℝ,
      ∑ r, ∑ o, mass r o * F r.val = ∑ r, ∑ o, mass r o * F o.val.1) :
    Entropy.cond mass ≤ t * log Strip.L := by
  refine cond_le (G := 1) ⟨nonneg, total, support, marginals, ?_⟩
  simpa only [Nat.cast_one, log_one, mul_zero] using Entropy.cond_nonneg nonneg

end Growth1324.Forest.EdgeBound
