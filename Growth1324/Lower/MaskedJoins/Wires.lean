module

public import Growth1324.Lower.MaskedJoins.Witness

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open PositiveCircuit BlockRenewal
noncomputable section
variable {B : Library} {h : ℝ} {n k m : ℕ}

def operand (hh : PriceOK h) (b : Bool) : Expr B :=
  Expr.sum fun j : Fin B.m =>
    if b then .mul (.input (flat j)) (.lit ⟨h^(j.val+1),pow_nonneg hh.1.le _⟩)
    else .input (flat j)

theorem operand_value (hh : PriceOK h) (b : Bool) (t : Table B) (v : Values B) :
    Expr.value h t v (operand hh b) = arg h v b := by
  rw [operand,Expr.value_sum]
  cases b <;> rfl

/-- Local syntactic labelling of source addresses. Parameter slots
include the scalar constants. No numerical identities are required. -/
structure Wiring (hh : PriceOK h) (out : Index B → Expr B) (d : Source n k m) where
  coord : Fin n ≃ Index B
  key : Fin k → Parameter B
  label : Fin m → Expr B
  load : ∀ i s, d.node i = .input s → label i = .input (coord s)
  parameter : ∀ i j, d.node i = .param j → label i = .param (key j)
  plus : ∀ i a b, d.node i = .add a b → label i = .add (label a) (label b)
  times : ∀ i a b, d.node i = .mul a b → label i = .mul (label a) (label b)
  inverse : ∀ i a, d.node i = .recip a →
    ∃ b, label i = .geom b ∧ label a = operand hh b
  outputs : ∀ s : Fin n, label d.outputs[s] = out (coord s)

namespace Wiring
variable {hh : PriceOK h} {out : Index B → Expr B} {d : Source n k m}
    (W : Wiring hh out d)

def inputs (v : Values B) := v ∘ W.coord
def parameters (t : Table B) := coeff t ∘ W.key
def lowered (g : Graph n) (v : Values B) : Values B := g.eval (W.inputs v) ∘ W.coord.symm

theorem wire (t : Table B) (v : Values B) (i : Fin m) :
    d.exactValue (W.parameters t) (W.inputs v) i = Expr.value h t v (W.label i) := by
  unfold Source.exactValue
  refine d.inductionWire (fun j =>
    d.interp (W.parameters t) (fun x => 1 / (1-x)) (W.inputs v) j =
      Expr.value h t v (W.label j)) ?_ ?_ ?_ ?_ ?_ i
  · intro j s e
    rw [d.interp_node,e,W.load j s e]; rfl
  · intro j s e
    rw [d.interp_node,e,W.parameter j s e]; rfl
  · intro j a b e ha hb
    rw [d.interp_node,e,Op.run,ha,hb,W.plus j a b e]; rfl
  · intro j a b e ha hb
    rw [d.interp_node,e,Op.run,ha,hb,W.times j a b e]; rfl
  · intro j a e ha
    obtain ⟨b,u,z⟩ := W.inverse j a e
    rw [d.interp_node,e,Op.run,ha,z,operand_value,u,Expr.value,one_div]

theorem arguments (t : Table B) (v : Values B) (i a : Fin m) (e : d.node i = .recip a) :
    d.exactValue (W.parameters t) (W.inputs v) a = U v ∨
      d.exactValue (W.parameters t) (W.inputs v) a = discount h v := by
  obtain ⟨b,_,z⟩ := W.inverse i a e
  rw [W.wire,z,operand_value]
  cases b
  · exact .inl rfl
  · exact .inr rfl

theorem exact_eval (t : Table B) (v : Values B) (s : Fin n) :
    d.exactEval (W.parameters t) (W.inputs v) s = Expr.value h t v (out (W.coord s)) := by
  rw [Source.exactEval,W.wire,W.outputs]

theorem compare {t : Table B} {v : Values B} (hv : Inside v)
    {g : Graph n} {r : Routing m g.Wire} {q : Fin k → Fraction}
    (check : d.check g r q = true) (bounds : ∀ j, (q j).real ≤ W.parameters t j) :
    0 ≤ W.lowered g v ∧ W.lowered g v ≤ fun i => Expr.value h t v (out i) := by
  have a : 0 ≤ W.inputs v := fun i => hv.1 (W.coord i)
  have l := discount_bounds hh.1.le hh.2 hv.1
  have le := Source.simultaneous check a le_rfl bounds (W.arguments t v) l.1 l.2 hv.2
  refine ⟨fun i => g.eval_nonneg a (W.coord.symm i),fun i => ?_⟩
  have b := le (W.coord.symm i)
  rw [W.exact_eval,W.coord.apply_symm_apply] at b
  exact b

end Wiring
end
end Growth1324.Lower.MaskedJoins
