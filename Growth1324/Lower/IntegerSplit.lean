module

public import Growth1324.Lower.IntegerSplit.Balance

@[expose] public section

/-!
# Integer splitting certificates

The wire and graph encoding is that of PositiveCircuit.Layout. After the
complete layout, append S, D, the n anchor words x, the n load words P and
the m forward words z (m = layout.size, including all n implicit inputs).
All are unbounded naturals, in increasing index order. Reject missing or
trailing words. Use the corresponding Fin-indexed functions in Data and
the last m words as the third argument to accept. The typed format also
works directly with vector literals and Fin indexing.

For example, the symbolic record

    n=1 | chunks=1 | start=1 stop=3 count=2 | (2,0,0) (3,1,1)
    outputs=[2] | S D | [x] | [P] | [x, 2*x, (2*x)*(2*x)/S]

has two repeated-operand gates. The seed pending vector is [0,0,P].
After the product it is [0,2*P,0]. After the sum it is [2*P,0,0]
with charge 2*x, provided the gates are active and the output positive.
The remaining input record credits 2*P to the only slot. These are
schema illustrations, with no assertion of a positive score.

Acceptance means exactly accept = true. It checks Layout.check, S > 0,
0 < x ≤ S and positive output words, every local forward equation, then
successful backward replay from seed in descending address order. Each
active gate requires a positive word. finish checks zero pending loads,
B ≥ P and a strictly positive score. score sums the signed floor gain
minus D times the signed load excess per slot, then subtracts the charge.

Count logical records separately from arithmetic cost. Count m forward
and m backward records, including inactive gates, n output records (address,
seed credit and gain), and 1+n setup records (header and one anchor/load
pair per slot including its final excess test). The zero pending check
belongs to the backward records. Count layout chunks separately as framing.
The direct seed definition scans n slots per wire. Logical counts do not
measure these scans, reductions, bit operations or proof sizes.

To reduce in pieces, prove segment = true for each ascending address list
with explicit entry and exit State values (m pending words, n input totals,
one accumulated charge). Use compose from the high end, sharing the exact
boundary state. assemble requires the concatenation to equal order, the
initial state to equal seed by construction, and setup and finish to pass.
The segment equalities may be opaque theorems proved by kernel reduction.
-/

namespace Growth1324.Lower.IntegerSplit
open PositiveCircuit

theorem gain_le (p : ℕ) {v x : ℕ} (hv : 0 < v) (hx : 0 < x) :
    (gain p v x : ℝ) ≤ p * Real.log ((v : ℝ) / x) := by
  have hd : gain p v x * (v : ℤ) ≤ (p : ℤ) * ((v : ℤ) - x) :=
    Int.ediv_mul_le _ (by positivity)
  have h : (gain p v x : ℝ) * v ≤ (p : ℝ) * ((v : ℝ) - x) := by exact_mod_cast hd
  have hv' : 0 < (v : ℝ) := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (by positivity : 0 < (v : ℝ) / x)) (Nat.cast_nonneg p))
  rw [inv_div]
  apply (le_div_iff₀ hv').2 h |>.trans
  exact le_of_eq (by field_simp)

theorem output_bound {s v x : ℕ} {y u : ℝ} (hs : 0 < s) (hv : 0 < v) (hx : 0 < x)
    (hy : 0 < y) (h : y ≤ u) :
    pot s v y + Real.log ((v : ℝ) / x) ≤ pot s x u := by
  unfold pot
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  calc
    _ = y / ((x : ℝ) / s) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)

theorem coordinate {s v x p b d : ℕ} {y u : ℝ} (hs : 0 < s) (hv : 0 < v) (hx : 0 < x)
    (hy : 0 < y) (h : y ≤ u) (hb : p ≤ b) (hl : -(d : ℝ) ≤ pot s x u) :
    (gain p v x : ℝ) - d * ((b : ℝ) - p) ≤ b * pot s x u - p * pot s v y := by
  have h1 := mul_le_mul_of_nonneg_left (output_bound hs hv hx hy h) (Nat.cast_nonneg (α := ℝ) p)
  have h2 := mul_le_mul_of_nonneg_left hl
    (sub_nonneg.mpr (show (p : ℝ) ≤ b by exact_mod_cast hb))
  linarith only [gain_le p hv hx, h1, h2]

variable {n : ℕ} (g : Graph n) (c : Data n) (z : g.Wire → ℕ)

theorem checks (h : check g c z = true) :
    (0 < c.scale ∧ ∀ j, 0 < c.x j ∧ c.x j ≤ c.scale ∧ 0 < z (g.output j)) ∧
    forward g c z (order g) = true ∧
    ∃ b, backward g z (order g) (seed g c) = some b ∧
      (∀ i, b.pending i = 0) ∧ (∀ j, c.load j ≤ b.inputs j) ∧ 0 < score g c z b := by
  simp only [check, setup, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  have e := h.2
  split at e
  · contradiction
  next b hb => exact ⟨b, hb, of_decide_eq_true e⟩

/-- No positive supersolution in the prescribed logarithmic range. -/
theorem excludes (h : check g c z = true) :
    ¬ ∃ u : Fin n → ℝ, (∀ j, 0 < u j) ∧ g.eval u ≤ u ∧
      ∀ j, -(c.loss : ℝ) ≤ Real.log (u j / ((c.x j : ℝ) / c.scale)) := by
  rintro ⟨u, hu, he, hl⟩
  obtain ⟨⟨hs, hx⟩, hf, b, hb, hz, hB, hscore⟩ := checks g c z h
  have hm := telescope g c z u hs hf hu hb
  rw [mass_seed, mass] at hm
  have zero : dot b.pending (wirePot g c z u) = 0 := by simp [dot, hz]
  rw [zero, zero_add] at hm
  have bound : (score g c z b : ℝ) ≤
      (dot b.inputs (inputPot c u) - dot c.load (fun j => wirePot g c z u (g.output j))) -
        b.charge := by
    unfold score dot
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply sub_le_sub _ le_rfl
    refine Finset.sum_le_sum fun j _ => ?_
    have hp := supported g c z u hs hf hu (g.output j) (hx j).2.2
    exact coordinate hs (hx j).2.2 (hx j).1 hp (he j) (hB j) (hl j)
  have hp : 0 < (score g c z b : ℝ) := by exact_mod_cast hscore
  linarith only [bound, hp, hm]

theorem from_power {s x d : ℕ} {u : ℝ} (hx : 0 < x) (hxs : x ≤ s)
    (h : (2 : ℝ) ^ (-(d : ℤ)) ≤ u) : -(d : ℝ) ≤ Real.log (u / ((x : ℝ) / s)) := by
  have hs := hx.trans_le hxs
  have hp : 0 < (2 : ℝ) ^ (-(d : ℤ)) := by positivity
  have hu := hp.trans_le h
  have hx' : (x : ℝ) / s ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hxs)
  apply le_trans _ (Real.log_le_log hp (h.trans (le_div_self hu.le (by positivity) hx')))
  rw [Real.log_zpow, Int.cast_neg, Int.cast_natCast]
  have h2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact neg_le_neg (mul_le_of_le_one_right (Nat.cast_nonneg d) h2) |>.trans_eq
    (neg_mul _ _).symm

theorem excludes_power (h : check g c z = true) :
    ¬ ∃ u : Fin n → ℝ, g.eval u ≤ u ∧ ∀ j, (2 : ℝ) ^ (-(c.loss : ℤ)) ≤ u j := by
  rintro ⟨u, he, hu⟩
  have hx := (checks g c z h).1.2
  exact excludes g c z h ⟨u, fun j => lt_of_lt_of_le (by positivity) (hu j), he,
    fun j => from_power (hx j).1 (hx j).2.1 (hu j)⟩

theorem accepted (l : Layout n) (t : Fin l.size → ℕ) (h : accept l c t = true) :
    ∃ e : l.check = true, check ⟨l, e⟩ c t = true := by
  unfold accept at h
  split at h
  · exact ⟨_, h⟩
  · contradiction

end Growth1324.Lower.IntegerSplit

open Growth1324.Lower.IntegerSplit
