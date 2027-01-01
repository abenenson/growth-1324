module

public import Growth1324.Lower.MaskedJoins.Discount

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open BlockRenewal
open scoped ENNReal Classical
noncomputable section

/-- Finite positive expressions before attaching the trailing factor
and the aligned tensor. Only the discounted first return is inverted. -/
inductive Formula (B : Library)
  | lit (x : ℝ) (ok : 0 ≤ x)
  | input (i : Index B)
  | add (a b : Formula B)
  | mul (a b : Formula B)
  | factor

variable {B : Library} {h : ℝ}
abbrev Values (B : Library) := Index B → ℝ
def Inside (v : Values B) := 0 ≤ v ∧ U v < 1
def PriceOK (h : ℝ) := 0 < h ∧ h ≤ 1

def Formula.eval (h : ℝ) (v : Values B) : Formula B → ℝ
  | .lit x _ => x
  | .input i => v i
  | .add a b => eval h v a + eval h v b
  | .mul a b => eval h v a * eval h v b
  | .factor => (1 - discount h v)⁻¹

theorem Formula.nn (e : Formula B) (hh : PriceOK h) {v : Values B} (hv : Inside v) :
    0 ≤ e.eval h v := by
  induction e with
  | lit _ ok => exact ok
  | input i => exact hv.1 i
  | add _ _ a b => exact add_nonneg a b
  | mul _ _ a b => exact mul_nonneg a b
  | factor => exact inv_nonneg.mpr (sub_nonneg.mpr
      ((discount_bounds hh.1.le hh.2 hv.1).2.trans hv.2.le))

def Built (h : ℝ) (f : Values B → ℝ≥0∞) :=
  ∃ e : Formula B, ∀ v, Inside v → f v = ENNReal.ofReal (e.eval h v)

namespace Built
variable {f g : Values B → ℝ≥0∞}

theorem const (x : ℝ) (ok : 0 ≤ x) :
    Built (B := B) h (fun _ => ENNReal.ofReal x) :=
  ⟨.lit x ok,fun _ _ => rfl⟩

theorem zero : Built (B := B) h (fun _ => 0) :=
  ⟨.lit 0 le_rfl,fun _ _ => ENNReal.ofReal_zero.symm⟩

theorem one : Built (B := B) h (fun _ => 1) :=
  ⟨.lit 1 zero_le_one,fun _ _ => ENNReal.ofReal_one.symm⟩

theorem input (i : Index B) : Built h (fun v => nn v i) :=
  ⟨.input i,fun _ _ => rfl⟩

theorem factor : Built (B := B) h (fun v => ENNReal.ofReal (1-discount h v)⁻¹) :=
  ⟨.factor,fun _ _ => rfl⟩

theorem congr (a : Built h f) (e : ∀ v, Inside v → g v = f v) : Built h g := by
  obtain ⟨l,hl⟩ := a
  exact ⟨l,fun v hv => (e v hv).trans (hl v hv)⟩

theorem add (a : Built h f) (b : Built h g) (hh : PriceOK h) :
    Built h (fun v => f v + g v) := by
  obtain ⟨l,hl⟩ := a
  obtain ⟨r,hr⟩ := b
  exact ⟨.add l r,fun v hv => by simp only [hl v hv,hr v hv,Formula.eval,
    ENNReal.ofReal_add (l.nn hh hv) (r.nn hh hv)]⟩

theorem mul (a : Built h f) (b : Built h g) (hh : PriceOK h) :
    Built h (fun v => f v * g v) := by
  obtain ⟨l,hl⟩ := a
  obtain ⟨r,hr⟩ := b
  exact ⟨.mul l r,fun v hv => by simp only [hl v hv,hr v hv,Formula.eval,
    ENNReal.ofReal_mul (l.nn hh hv)]⟩

theorem sum {α : Type} [Finite α] (hh : PriceOK h)
    {F : α → Values B → ℝ≥0∞} (a : ∀ i, Built h (F i)) :
    Built h (fun v => ∑' i, F i v) := by
  let := Fintype.ofFinite α
  simp only [tsum_fintype]
  generalize (Finset.univ : Finset α) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (a i).add ih hh

end Built
end
end Growth1324.Lower.MaskedJoins
