module

public import Growth1324.Lower.TreeCoefficients.Outputs

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open BlockRenewal MaskedJoins PositiveCircuit
noncomputable section

/-- Coordinates, parameter addresses and labels for a particular source.
All proof obligations on the instructions are local to a single wire. -/
structure Program (B : Library) (n k m : ℕ) where
  coord : Fin n ≃ Index B
  key : Fin k → Address B
  label : Fin m → Label B
  flag : Fin m → Bool
  flats : Listing (Fin B.m)
  indices : Listing (Index B)
  num : Index B → Label B
  budget : ℕ

namespace Program
variable {B : Library} {n k m : ℕ} (P : Program B n k m)

def gate (h : ℚ) (i : Fin m) : Op n k (Fin m) → Prop
  | .input s => P.label i = .input (P.coord s)
  | .param j => P.label i = .param (P.key j)
  | .add a b => P.label i = .add (P.label a) (P.label b)
  | .mul a b => P.label i = .mul (P.label a) (P.label b)
  | .recip a => P.label i = .geom (P.flag i) ∧
      P.label a = Label.operandList h (P.flag i) P.flats

structure Checks (L : ReadingMap B) (r : ℚ) (d : Source n k m) : Prop where
  primitive : ∀ i, Recipe L (1-r) (.start i) (P.num i)
  wires : ∀ i, P.gate (1-r) i (d.node i)
  outputs : ∀ s : Fin n, P.label d.outputs[s] =
    Label.output P.budget P.indices P.num (P.coord s)

def inputs (v : Values B) := v ∘ P.coord
def parameters (t : Table B) := Label.price t ∘ P.key
def lowered (g : Graph n) (v : Values B) : Values B := g.eval (P.inputs v) ∘ P.coord.symm

variable {P} {L : ReadingMap B} {r : ℚ} {d : Source n k m} (ok : P.Checks L r d)
include ok

theorem Checks.wire (t : Table B) (v : Values B) (i : Fin m) :
    d.exactValue (P.parameters t) (P.inputs v) i =
      (P.label i).eval ((1-r : ℚ) : ℝ) t v := by
  have law (j : Fin m) (op) (e : d.node j = op) : P.gate (1-r) j op := e ▸ ok.wires j
  refine d.inductionWire (fun j =>
    d.interp (P.parameters t) (fun x => 1 / (1-x)) (P.inputs v) j =
      (P.label j).eval ((1-r : ℚ) : ℝ) t v) ?_ ?_ ?_ ?_ ?_ i
  · intro j s e
    have a := law j _ e
    rw [gate] at a
    rw [d.interp_node,e,a]; rfl
  · intro j s e
    have a := law j _ e
    rw [gate] at a
    rw [d.interp_node,e,a]; rfl
  · intro j a b e ha hb
    have u := law j _ e
    rw [gate] at u
    rw [d.interp_node,e,Op.run,ha,hb,u]; rfl
  · intro j a b e ha hb
    have u := law j _ e
    rw [gate] at u
    rw [d.interp_node,e,Op.run,ha,hb,u]; rfl
  · intro j a e ha
    have u := law j _ e
    rw [gate] at u
    rw [d.interp_node,e,Op.run,ha,u.2,Label.operandList_eval,u.1,Label.eval,one_div]

theorem Checks.operands (t : Table B) (v : Values B) (i a : Fin m)
    (e : d.node i = .recip a) :
    d.exactValue (P.parameters t) (P.inputs v) a = U v ∨
    d.exactValue (P.parameters t) (P.inputs v) a = discount (1-(r : ℝ)) v := by
  have u := ok.wires i
  rw [e,gate] at u
  rw [ok.wire,u.2,Label.operandList_eval,Rat.cast_sub,Rat.cast_one]
  cases P.flag i
  · exact .inl rfl
  · exact .inr rfl

theorem Checks.output (t : Table B) (v : Values B) (s : Fin n) :
    d.exactEval (P.parameters t) (P.inputs v) s =
      (Label.output P.budget P.indices P.num (P.coord s)).eval (1-(r : ℝ)) t v := by
  rw [Source.exactEval,ok.wire,ok.outputs,Rat.cast_sub,Rat.cast_one]

end Program
end
end Growth1324.Lower.TreeCoefficients
