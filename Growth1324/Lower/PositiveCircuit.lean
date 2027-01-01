module

public import Growth1324.Lower.PositiveCircuit.Source

@[expose] public section

/-!
# Positive circuits

For a graph alone, decode Layout and check Layout.check. For a substitution
also supply (n, k, m), the m source instructions in address order, the n
source outputs, k lowered fractions in parameter order and the Routing.
The arity must agree. All slots and wires use zero-based indexing.
Read each fraction as (num, predDen) and each block in declaration order.
Source.check compares local instructions and all output positions.
Source.substitution combines that Boolean test with the analytic comparisons.
-/

namespace Growth1324.Lower.PositiveCircuit

theorem discard_iff (c : ℝ) : (Fraction.mk 0 0).real ≤ c ↔ 0 ≤ c := by
  simp [Fraction.real, Fraction.rat]

namespace Source

variable {n k m : ℕ} {d : Source n k m} {g : Graph n} {r : Routing m g.Wire}
  {q : Fin k → Fraction} {c : Fin k → ℝ} {x y : Fin n → ℝ}

theorem value_preserved (h : d.check g r q = true) (x : Fin n → ℝ) (i : Fin m) :
    g.value x (r.wire i) = d.lowerValue q x i := by
  unfold lowerValue
  refine d.inductionWire
    (fun j => g.value x (r.wire j) = d.interp (fun p => (q p).real) geom32 x j)
    ?_ ?_ ?_ ?_ ?_ i
  · intro j s e
    have l := (d.checks g r q h).1 j
    simp only [localCheck, e, decide_eq_true_eq] at l
    rw [Graph.value_node, l, interp_node, e]; rfl
  · intro j p e
    have l := (d.checks g r q h).1 j
    simp only [localCheck, e, decide_eq_true_eq] at l
    rw [Graph.value_node, l, interp_node, e]; rfl
  · intro j a b e ha hb
    have l := (d.checks g r q h).1 j
    simp only [localCheck, e, decide_eq_true_eq] at l
    rw [Graph.value_add x l, ha, hb, interp_node d _ _ x j, e]; rfl
  · intro j a b e ha hb
    have l := (d.checks g r q h).1 j
    simp only [localCheck, e, decide_eq_true_eq] at l
    rw [Graph.value_mul x l, ha, hb, interp_node d _ _ x j, e]; rfl
  · intro j a e ha
    have l := (d.checks g r q h).1 j
    simp only [localCheck, e, decide_eq_true_eq] at l
    rw [Graph.value_block x l, ha, interp_node d _ _ x j, e]; rfl

theorem eval_preserved (h : d.check g r q = true) (x : Fin n → ℝ) :
    g.eval x = d.lowerEval q x := by
  funext s
  rw [Graph.eval_output, ← (d.checks g r q h).2 s]
  exact value_preserved h x _

/-- Simultaneous substitution at every address, independent of a target layout. -/
theorem lower_bound (hx : 0 ≤ x) (hxy : x ≤ y) (hc : ∀ p, (q p).real ≤ c p)
    (safe : d.Safe c y) (i : Fin m) :
    0 ≤ d.lowerValue q x i ∧ d.lowerValue q x i ≤ d.exactValue c y i := by
  refine d.inductionWire
    (fun j => 0 ≤ d.lowerValue q x j ∧ d.lowerValue q x j ≤ d.exactValue c y j)
    ?_ ?_ ?_ ?_ ?_ i
  · intro j s e
    rw [lowerValue, exactValue, interp_node, interp_node d c, e]
    exact ⟨hx s, hxy s⟩
  · intro j p e
    rw [lowerValue, exactValue, interp_node, interp_node d c, e]
    exact ⟨(q p).nonneg, hc p⟩
  · intro j a b e ha hb
    rw [lowerValue, exactValue, interp_node, interp_node d c, e]
    exact ⟨add_nonneg ha.1 hb.1, add_le_add ha.2 hb.2⟩
  · intro j a b e ha hb
    rw [lowerValue, exactValue, interp_node, interp_node d c, e]
    exact ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)⟩
  · intro j a e ha
    rw [lowerValue, exactValue, interp_node, interp_node d c, e]
    refine ⟨?_, geom32_le ha.1 ha.2 (safe j a e).2⟩
    change 0 ≤ geom32 (d.lowerValue q x a)
    rw [geom32_eq]
    exact Finset.sum_nonneg fun i _ => pow_nonneg ha.1 i

theorem substitution (h : d.check g r q = true) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hc : ∀ p, (q p).real ≤ c p) (safe : d.Safe c y) :
    g.eval x ≤ d.exactEval c y := by
  rw [eval_preserved h]
  exact fun s => (lower_bound hx hxy hc safe d.outputs[s]).2

/-- Every reciprocal may be reused arbitrarily. The two arguments can coincide. -/
theorem simultaneous {U l : ℝ} (h : d.check g r q = true) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hc : ∀ p, (q p).real ≤ c p)
    (args : ∀ i a, d.node i = .recip a → d.exactValue c y a = U ∨ d.exactValue c y a = l)
    (hl : 0 ≤ l) (hlu : l ≤ U) (hu : U < 1) :
    g.eval x ≤ d.exactEval c y := by
  apply substitution h hx hxy hc
  intro i a e
  rcases args i a e with eq | eq
  · rw [eq]; exact ⟨hl.trans hlu, hu⟩
  · rw [eq]; exact ⟨hl, hlu.trans_lt hu⟩

end Source
end Growth1324.Lower.PositiveCircuit

open Growth1324.Lower.PositiveCircuit
