module

public import Growth1324.Lower.MarkedPairs.MarkedDensity
public import Growth1324.Lower.MarkedPairs.PathProducts

/-! # Soundness for scored domino certificates

The path sums refer to actual local shuffle multiplicities. The analytic
inputs are individual mark slopes and stationarity of the size parameter.
No growth or convergence hypothesis about the trial weights is needed.
-/
@[expose] public section
namespace Domino
open Finset Filter Topology Transfer Endpoint Balance
noncomputable section

/-- A family of paths for one pair of exterior shapes. Entries on the
retained positions are taken from an integer-certified endpoint table. -/
structure Paths (r t k : ℕ) (B wanted available : ℝ) where
  a : Rows
  b : Rows
  table : Table a b
  N : ℕ
  d : Fin N → Trace a b (r+t) k B
  w : Fin N → ℝ
  boundary : ℕ → Fin N → ℝ
  nn : ∀ i, 0 ≤ w i
  cover : wanted ≤ ∑ i, w i
  bn : ∀ j ≤ t*k, ∀ i, 0 ≤ boundary j i
  split : ∀ j ≤ t*k, ∀ i, w i ≤ boundary j i * ∏ l ∈ range (r*k),
    a.mass ((d i).l l) * b.mass ((d i).r (l+j))
  fit : ∀ j ≤ t*k, (∑ i, boundary j i * ∏ l ∈ range (r*k),
    table.K ((d i).l l) ((d i).r (l+j))) ≤ available

/-- Finite data for a block of repeated reflected pairs. -/
structure Block (z W B C : ℝ) (k r t : ℕ) where
  sizes : Finset ℕ
  left : Transfer.Vector
  right : Transfer.Vector
  ln : ∀ m ∈ sizes, ∀ p, 0 ≤ left m p
  rn : ∀ m ∈ sizes, ∀ p, 0 ≤ right m p
  large : (W^2)^r ≤ mass z sizes left right
  links : ∀ m ∈ sizes, ∀ n ∈ sizes, ∀ p q,
    Paths r t k B (right m p * left n q) (C * connector z sizes p q)

theorem block_repeatable {z W B : ℝ} (k : ℕ) (hB : 0 ≤ B)
    (build : ∀ t : ℕ, 0 < t → ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r →
      Nonempty (Block z W B C k r t)) : Repeatable z W := by
  apply repeatable k hB
  intro t ht
  obtain ⟨C,hC,data⟩ := build t ht
  refine ⟨C,hC,?_⟩
  intro r hr
  obtain ⟨d⟩ := data r hr
  refine ⟨⟨d.sizes,d.left,d.right,d.ln,d.rn,d.large,?_⟩⟩
  intro m hm n hn p q
  let u := d.links m hm n hn p q
  exact u.table.toMatch u.d u.w u.boundary u.nn u.cover u.bn u.split u.fit

/-- The weight of one marked object after changing from the reference law
to the trial rates. The separate constant is the per-vertex log term. -/
def trialWeight {ι : Type} {l : ℕ} (n : ι → ℕ) (w : ι → ℝ) (c : ℝ)
    (cost : Fin l → ℝ) (mark : Fin l → ι → ℝ) (i : ι) :=
  w i * Real.exp (c * n i + ∑ a, cost a * mark a i)

/-- An abstract certificate using scored pairs. The family of objects
and their marks can vary with the witness. The repetition test is local
to a fixed finite group with one common counter vector. -/
structure ScoredCertificate (g : ℝ) where
  positive : 0 < g
  Object : Type
  n : Object → ℕ
  w : Object → ℝ
  nn : ∀ i, 0 ≤ w i
  q : ℕ → ℝ
  s : ℕ → ℝ
  qn : ∀ r, 0 ≤ q r
  qu : ∀ r, q r ≤ 1
  sn : ∀ r, 0 ≤ s r
  stationary : Tendsto (fun r ↦ s r * (1-q r)) atTop (𝓝 0)
  N : ℝ
  pos : 0 < N
  total : Slope n w q s (fun i ↦ (n i:ℝ)) N
  l : ℕ
  c : ℝ
  cost : Fin l → ℝ
  density : Fin l → ℝ
  mark : Fin l → Object → ℝ
  laws : ∀ a, Slope n w q s (mark a) (density a * N)
  test : 0 < c + ∑ a, cost a * density a
  d : ℕ
  K : ℕ
  tag : Object → Fin d → ℕ
  cap : ∀ i j, tag i j < K * max 1 (n i)
  groups : ∀ m a (u : Finset Object), (∀ i ∈ u, n i = m ∧ tag i = a) →
    ∃ (k : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ t : ℕ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r →
        Nonempty (Block g⁻¹ (∑ i ∈ u, trialWeight n w c cost mark i) B C k r t)

/-- From marked densities and integer-tested endpoint products to the
ordinary 1324-avoidance limit. -/
theorem scored_soundness {g : ℝ} (h : ScoredCertificate g) : g ≤ stanleyWilf1324 := by
  refine density_lower h.positive h.nn h.qn h.qu h.sn h.stationary h.pos h.total
    h.c h.cost h.density h.mark h.laws h.test (counters h.tag h.cap ?_)
  intro m a u hu
  obtain ⟨k,B,hB,build⟩ := h.groups m a u hu
  exact block_repeatable k hB build

end
end Domino
