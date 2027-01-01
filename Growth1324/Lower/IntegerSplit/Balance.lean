module

public import Growth1324.Lower.IntegerSplit.Replay

@[expose] public section

namespace Growth1324.Lower.IntegerSplit
open PositiveCircuit

noncomputable section

def dot {m : ℕ} (w : Fin m → ℕ) (f : Fin m → ℝ) := ∑ i, (w i : ℝ) * f i

theorem dot_bump {m : ℕ} (w : Fin m → ℕ) (i : Fin m) (k : ℕ) (f : Fin m → ℝ) :
    dot (bump w i k) f = dot w f + k * f i := by
  simp [dot, bump, add_mul, ite_mul, Finset.sum_add_distrib]

variable {n : ℕ} (g : Graph n) (c : Data n) (z : g.Wire → ℕ) (u : Fin n → ℝ)

def wirePot (i : g.Wire) := pot c.scale (z i) (g.value u i)
def inputPot (j : Fin n) := pot c.scale (c.x j) (u j)

def mass (a : State g) :=
  dot a.pending (wirePot g c z u) + dot a.inputs (inputPot c u) - a.charge

theorem mass_seed :
    mass g c z u (seed g c) = dot c.load (fun j => wirePot g c z u (g.output j)) := by
  simp only [mass, seed, dot, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
    sub_zero, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem mass_clear (a : State g) (i : g.Wire) :
    mass g c z u (clear g a i) + a.pending i * wirePot g c z u i = mass g c z u a := by
  have e : bump (clear g a i).pending i (a.pending i) = a.pending := by
    funext j
    by_cases h : i = j <;> simp [clear, bump, h]
  have h := dot_bump (clear g a i).pending i (a.pending i) (wirePot g c z u)
  rw [e] at h
  simp only [mass, h]
  unfold clear
  ring

theorem forward_all (h : forward g c z (order g) = true) (i : g.Wire) :
    z i = target g c z (g.node i) := by
  simpa [forward, order, List.all_eq_true] using
    (List.all_eq_true.mp h i (List.mem_finRange i))

theorem supported (hs : 0 < c.scale) (hf : forward g c z (order g) = true)
    (hu : ∀ j, 0 < u j) (i : g.Wire) : 0 < z i → 0 < g.value u i := by
  have nn := g.value_nonneg (x := u) (fun j => (hu j).le)
  refine g.inductionWire (fun k => 0 < z k → 0 < g.value u k) ?_ ?_ ?_ ?_ i
  · intro k j e _
    rw [g.value_node, e]
    exact hu j
  · intro k q e hk
    have h := forward_all g c z hf k
    rw [e] at h
    rw [g.value_node, e]
    exact lt_of_lt_of_le (by positivity) (lit_floor q hs (z := z k) h)
  · intro k l r e hl hr hk
    have h := forward_all g c z hf k
    simp only [e, target] at h
    rw [g.value_node, e]
    by_cases hp : 0 < z l
    · exact add_pos_of_pos_of_nonneg (hl hp) (nn r)
    · exact add_pos_of_nonneg_of_pos (nn l) (hr (by omega))
  · intro k l r e hl hr hk
    have h := forward_all g c z hf k
    simp only [e, target] at h
    rw [g.value_node, e]
    rw [h] at hk
    exact mul_pos (hl (mul_support hk).1) (hr (mul_support hk).2)

theorem send_le (hs : 0 < c.scale) (hf : forward g c z (order g) = true)
    (hu : ∀ j, 0 < u j) (a : State g) (p : ℕ) (i : g.Wire) (hi : 0 < z i) :
    mass g c z u (send g z a p (z i) (g.node i)) ≤
      mass g c z u a + p * wirePot g c z u i := by
  have nn := g.value_nonneg (x := u) (fun j => (hu j).le)
  have pos := supported g c z u hs hf hu
  have ht := pos i hi
  have eq := forward_all g c z hf i
  have ev := g.value_node u i
  cases e : g.node i <;> simp only [e, target, Instr.run] at eq ev
  case input j =>
    simp only [send, mass, dot_bump, wirePot, inputPot, ev, eq]
    exact le_of_eq (by ring)
  case lit q =>
    have hq : 0 ≤ pot c.scale (z i) q.real :=
      Real.log_nonneg ((one_le_div (by positivity)).2 (lit_floor q hs eq))
    simp only [send, wirePot, ev]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hq)
  case add l r =>
    rw [ev] at ht
    have h := add_bound p hs hi eq (nn l) (nn r) ht (pos l) (pos r)
    simp only [send, credit, mass, dot_bump, wirePot, ev, Nat.cast_add]
    linarith only [h]
  case mul l r =>
    obtain ⟨hl, hr⟩ := mul_support (eq ▸ hi : 0 < z l * z r / c.scale)
    have h := mul_le_mul_of_nonneg_left (mul_bound hs hi eq (pos l hl) (pos r hr))
      (Nat.cast_nonneg (α := ℝ) p)
    simp only [send, credit, mass, dot_bump, wirePot, ev]
    linarith only [h]

theorem step_le (hs : 0 < c.scale) (hf : forward g c z (order g) = true)
    (hu : ∀ j, 0 < u j) {a b : State g} {i : g.Wire} (h : step g z i a = some b) :
    mass g c z u b ≤ mass g c z u a := by
  unfold step at h
  split at h
  · cases h
    exact le_rfl
  split at h
  · contradiction
  next hz =>
    cases h
    exact (send_le g c z u hs hf hu (clear g a i) _ i (Nat.pos_of_ne_zero hz)).trans_eq
      (mass_clear g c z u a i)

theorem telescope (hs : 0 < c.scale) (hf : forward g c z (order g) = true)
    (hu : ∀ j, 0 < u j) {a b : State g} {xs : List g.Wire}
    (h : backward g z xs a = some b) : mass g c z u b ≤ mass g c z u a := by
  induction xs generalizing b with
  | nil => cases h; exact le_rfl
  | cons i xs ih =>
    rw [backward] at h
    cases e : backward g z xs a with
    | none => simp [e] at h
    | some d =>
      rw [e] at h
      exact (step_le g c z u hs hf hu (a := d) (i := i) h).trans (ih e)

end
end Growth1324.Lower.IntegerSplit

open Growth1324.Lower.IntegerSplit
