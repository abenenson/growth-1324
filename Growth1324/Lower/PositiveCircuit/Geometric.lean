module

public import Growth1324.Lower.PositiveCircuit.Evaluation
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace Growth1324.Lower.PositiveCircuit

open Finset

noncomputable def geom32 (t : ℝ) : ℝ :=
  (1 + t) * (1 + t ^ 2) * (1 + t ^ 4) * (1 + t ^ 8) * (1 + t ^ 16)

theorem double_sum (t : ℝ) (k : ℕ) :
    ∑ i ∈ range (k + k), t ^ i = (∑ i ∈ range k, t ^ i) * (1 + t ^ k) := by
  rw [sum_range_add, mul_add, mul_one, mul_comm _ (t ^ k), Finset.mul_sum]
  simp only [pow_add]

theorem geom32_eq (t : ℝ) : geom32 t = ∑ i ∈ range 32, t ^ i := by
  rw [show 32 = 16 + 16 from rfl, double_sum, double_sum t 8, double_sum t 4,
    double_sum t 2, geom_sum_two, add_comm t 1]
  rfl

theorem geom32_zero : geom32 0 = 1 := by simp [geom32]

theorem geom32_le {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) (ht : t < 1) :
    geom32 s ≤ 1 / (1 - t) := by
  rw [geom32_eq]
  refine (sum_le_sum (s := range 32) (fun i _ => pow_le_pow_left₀ hs h i)).trans ?_
  rw [le_div_iff₀ (sub_pos.mpr ht), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg (hs.trans h) _)

/-- Auxiliary wire addresses in order of use. The base and result are separate.
The same one wire may be used in every block. -/
structure Block (A : Type) where
  one : A
  t2 : A
  t4 : A
  t8 : A
  t16 : A
  f1 : A
  f2 : A
  f4 : A
  f8 : A
  f16 : A
  p2 : A
  p3 : A
  p4 : A
  deriving Repr, DecidableEq

namespace Graph

variable {n : ℕ} (g : Graph n)

def wired (t r : g.Wire) (w : Block g.Wire) : Prop :=
  g.node w.one = .lit ⟨1, 0⟩ ∧
  g.node w.t2 = .mul t t ∧
  g.node w.t4 = .mul w.t2 w.t2 ∧
  g.node w.t8 = .mul w.t4 w.t4 ∧
  g.node w.t16 = .mul w.t8 w.t8 ∧
  g.node w.f1 = .add w.one t ∧
  g.node w.f2 = .add w.one w.t2 ∧
  g.node w.f4 = .add w.one w.t4 ∧
  g.node w.f8 = .add w.one w.t8 ∧
  g.node w.f16 = .add w.one w.t16 ∧
  g.node w.p2 = .mul w.f1 w.f2 ∧
  g.node w.p3 = .mul w.p2 w.f4 ∧
  g.node w.p4 = .mul w.p3 w.f8 ∧
  g.node r = .mul w.p4 w.f16

instance (t r : g.Wire) (w : Block g.Wire) : Decidable (g.wired t r w) := by
  unfold wired
  infer_instance

variable {g} {a b i : g.Wire}

theorem value_add (x : Fin n → ℝ) (h : g.node i = .add a b) :
    g.value x i = g.value x a + g.value x b := by rw [value_node, h]; rfl

theorem value_mul (x : Fin n → ℝ) (h : g.node i = .mul a b) :
    g.value x i = g.value x a * g.value x b := by rw [value_node, h]; rfl

theorem value_square (x : Fin n → ℝ) (h : g.node i = .mul a a)
    {s : ℝ} {k : ℕ} (ha : g.value x a = s ^ k) :
    g.value x i = s ^ (k + k) := by rw [value_mul x h, ha, pow_add]

theorem value_block (x : Fin n → ℝ) {t r : g.Wire} {w : Block g.Wire}
    (h : g.wired t r w) : g.value x r = geom32 (g.value x t) := by
  obtain ⟨o, s2, s4, s8, s16, f1, f2, f4, f8, f16, p2, p3, p4, p5⟩ := h
  have ho : g.value x w.one = 1 := by
    rw [value_node, o]
    simp [Instr.run, Fraction.real, Fraction.rat]
  have h2 := value_square x s2 (pow_one (g.value x t)).symm
  have h4 := value_square x s4 h2
  have h8 := value_square x s8 h4
  have h16 := value_square x s16 h8
  rw [value_mul x p5, value_mul x p4, value_mul x p3, value_mul x p2,
    value_add x f1, value_add x f2, value_add x f4, value_add x f8, value_add x f16,
    ho, h16, h8, h4, h2]
  rfl

end Graph
end Growth1324.Lower.PositiveCircuit

open Growth1324.Lower.PositiveCircuit
