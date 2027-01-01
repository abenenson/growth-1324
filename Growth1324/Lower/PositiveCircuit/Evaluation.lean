module

public import Growth1324.Lower.PositiveCircuit.Replay
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

namespace Growth1324.Lower.PositiveCircuit

noncomputable section

def Fraction.real (q : Fraction) : ℝ := q.rat

theorem Fraction.nonneg (q : Fraction) : 0 ≤ q.real := by
  apply Rat.cast_nonneg.mpr
  exact div_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)

namespace Graph

variable {n : ℕ} (g : Graph n)

def value (x : Fin n → ℝ) := g.fold Fraction.real x
def eval (x : Fin n → ℝ) (s : Fin n) := g.value x (g.output s)

theorem eval_output (x : Fin n → ℝ) (s : Fin n) :
    g.eval x s = g.value x (g.output s) := rfl

theorem value_node (x : Fin n → ℝ) (i : g.Wire) :
    g.value x i = (g.node i).run Fraction.real x (g.value x) :=
  g.fold_node _ _ _

theorem value_input (x : Fin n → ℝ) (s : Fin n) : g.value x (g.input s) = x s := by
  rw [value_node, node_input]; rfl

theorem rat_cast (x : Fin n → ℚ) :
    (fun i => ((g.fold Fraction.rat x i : ℚ) : ℝ)) = g.value (fun s => (x s : ℝ)) := by
  apply g.eq_fold
  intro i
  rw [fold_node]
  cases g.node i <;> simp [Instr.run, Fraction.real]

open MvPolynomial in
def polynomial : g.Wire → MvPolynomial (Fin n) ℝ :=
  g.fold (fun q => C q.real) X

theorem polynomial_eval (x : Fin n → ℝ) :
    (fun i => MvPolynomial.eval x (g.polynomial i)) = g.value x := by
  apply g.eq_fold
  intro i
  unfold polynomial
  rw [fold_node]
  cases g.node i <;> simp [Instr.run]

theorem value_nonneg {x : Fin n → ℝ} (hx : 0 ≤ x) (i : g.Wire) : 0 ≤ g.value x i := by
  refine g.inductionWire (fun j => 0 ≤ g.value x j) ?_ ?_ ?_ ?_ i
  · intro j s h
    rw [value_node, h]; exact hx s
  · intro j q h
    rw [value_node, h]; exact q.nonneg
  · intro j a b h ha hb
    rw [value_node, h]; exact add_nonneg ha hb
  · intro j a b h ha hb
    rw [value_node, h]; exact mul_nonneg ha hb

theorem eval_nonneg {x : Fin n → ℝ} (hx : 0 ≤ x) : 0 ≤ g.eval x :=
  fun s => g.value_nonneg hx (g.output s)

theorem value_mono {x y : Fin n → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    g.value x ≤ g.value y := by
  intro i
  refine g.inductionWire (fun j => g.value x j ≤ g.value y j) ?_ ?_ ?_ ?_ i
  · intro j s h
    rw [value_node, value_node g y, h]; exact hxy s
  · intro j q h
    rw [value_node, value_node g y, h]; exact le_rfl
  · intro j a b h ha hb
    rw [value_node, value_node g y, h]; exact add_le_add ha hb
  · intro j a b h ha hb
    rw [value_node, value_node g y, h]
    exact mul_le_mul ha hb (g.value_nonneg hx b) (g.value_nonneg (hx.trans hxy) a)

theorem eval_mono {x y : Fin n → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    g.eval x ≤ g.eval y :=
  fun s => g.value_mono hx hxy (g.output s)

theorem continuous_value (i : g.Wire) : Continuous (fun x => g.value x i) := by
  refine g.inductionWire (fun j => Continuous (fun x => g.value x j)) ?_ ?_ ?_ ?_ i
  · intro j s h
    simp only [show ∀ x, g.value x j = x s by intro x; rw [value_node, h]; rfl]
    exact continuous_apply s
  · intro j q h
    simp only [show ∀ x, g.value x j = q.real by intro x; rw [value_node, h]; rfl]
    exact continuous_const
  · intro j a b h ha hb
    simp only [show ∀ x, g.value x j = g.value x a + g.value x b by
      intro x; rw [value_node, h]; rfl]
    exact ha.add hb
  · intro j a b h ha hb
    simp only [show ∀ x, g.value x j = g.value x a * g.value x b by
      intro x; rw [value_node, h]; rfl]
    exact ha.mul hb

theorem continuous_eval : Continuous g.eval :=
  continuous_pi fun s => g.continuous_value (g.output s)

end Graph
end
end Growth1324.Lower.PositiveCircuit

open Growth1324.Lower.PositiveCircuit
