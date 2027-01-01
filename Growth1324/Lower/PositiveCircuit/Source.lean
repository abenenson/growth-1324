module

public import Growth1324.Lower.PositiveCircuit.Geometric

@[expose] public section

namespace Growth1324.Lower.PositiveCircuit

/-- The source graph has n inputs, k coefficient parameters and m addresses.
In a source record at position i, use tags 0 through 4 for input, parameter,
addition, multiplication and reciprocal. Payloads in order are one slot,
one parameter index, two earlier addresses, two earlier addresses and one
earlier address. The reciprocal means 1 / (1 - t). -/
inductive Op (n k : ℕ) (A : Type) where
  | input (s : Fin n)
  | param (p : Fin k)
  | add (a b : A)
  | mul (a b : A)
  | recip (a : A)
  deriving DecidableEq, Repr

structure Source (n k m : ℕ) where
  code : (i : Fin m) → Op n k (Fin i.val)
  outputs : Vector (Fin m) n

variable {n k m : ℕ} {A B : Type}

def Op.map (f : A → B) : Op n k A → Op n k B
  | .input s => .input s
  | .param p => .param p
  | .add a b => .add (f a) (f b)
  | .mul a b => .mul (f a) (f b)
  | .recip a => .recip (f a)

noncomputable def Op.run (c : Fin k → ℝ) (f : ℝ → ℝ)
    (x : Fin n → ℝ) (v : A → ℝ) : Op n k A → ℝ
  | .input s => x s
  | .param p => c p
  | .add a b => v a + v b
  | .mul a b => v a * v b
  | .recip a => f (v a)

namespace Source

variable (d : Source n k m)

def node (i : Fin m) : Op n k (Fin m) :=
  (d.code i).map (fun j => ⟨j.val, j.isLt.trans i.isLt⟩)

theorem inductionWire (P : Fin m → Prop)
    (load : ∀ i s, d.node i = .input s → P i)
    (param : ∀ i p, d.node i = .param p → P i)
    (add : ∀ i a b, d.node i = .add a b → P a → P b → P i)
    (mul : ∀ i a b, d.node i = .mul a b → P a → P b → P i)
    (recip : ∀ i a, d.node i = .recip a → P a → P i)
    (i : Fin m) : P i := by
  induction i using (measure (fun i : Fin m => i.val)).wf.induction with
  | h i ih =>
    have prev (j : Fin i.val) : P ⟨j.val, j.isLt.trans i.isLt⟩ := ih _ j.isLt
    cases e : d.code i with
    | input s => exact load i s (by rw [node, e]; rfl)
    | param p => exact param i p (by rw [node, e]; rfl)
    | add a b => exact add i _ _ (by rw [node, e]; rfl) (prev a) (prev b)
    | mul a b => exact mul i _ _ (by rw [node, e]; rfl) (prev a) (prev b)
    | recip a => exact recip i _ (by rw [node, e]; rfl) (prev a)

noncomputable section

def interp (c : Fin k → ℝ) (f : ℝ → ℝ) (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  (d.code i).run c f x (fun j => interp c f x ⟨j.val, j.isLt.trans i.isLt⟩)
termination_by i.val
decreasing_by exact j.isLt

theorem interp_node (c : Fin k → ℝ) (f : ℝ → ℝ) (x : Fin n → ℝ) (i : Fin m) :
    d.interp c f x i = (d.node i).run c f x (d.interp c f x) := by
  rw [interp, node]
  cases d.code i <;> rfl

def exactValue (c : Fin k → ℝ) := d.interp c (fun t => 1 / (1 - t))

def exactEval (c : Fin k → ℝ) (x : Fin n → ℝ) (s : Fin n) :=
  d.exactValue c x d.outputs[s]

def lowerValue (q : Fin k → Fraction) := d.interp (fun p => (q p).real) geom32

def lowerEval (q : Fin k → Fraction) (x : Fin n → ℝ) (s : Fin n) :=
  d.lowerValue q x d.outputs[s]

/-- Only exact reciprocal operands need a strict upper bound. -/
def Safe (c : Fin k → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i a, d.node i = .recip a → 0 ≤ d.exactValue c x a ∧ d.exactValue c x a < 1

end
end Source

/-- List images in source address order, then blocks in source address order
using the declared field order of Block. Entries for nonreciprocal gates are ignored.
There is one image per source address even if it has many consumers. -/
structure Routing (m : ℕ) (A : Type) where
  wire : Fin m → A
  block : Fin m → Block A

namespace Source

variable (d : Source n k m) (g : Graph n) (r : Routing m g.Wire) (q : Fin k → Fraction)

def localCheck (i : Fin m) : Bool :=
  match d.node i with
  | .input s => decide (g.node (r.wire i) = .input s)
  | .param p => decide (g.node (r.wire i) = .lit (q p))
  | .add a b => decide (g.node (r.wire i) = .add (r.wire a) (r.wire b))
  | .mul a b => decide (g.node (r.wire i) = .mul (r.wire a) (r.wire b))
  | .recip a => decide (g.wired (r.wire a) (r.wire i) (r.block i))

def check : Bool :=
  decide (∀ i, d.localCheck g r q i = true) &&
  decide (∀ s : Fin n, r.wire d.outputs[s] = g.output s)

theorem checks (h : d.check g r q = true) :
    (∀ i, d.localCheck g r q i = true) ∧ (∀ s : Fin n, r.wire d.outputs[s] = g.output s) := by
  simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using h

end Source
end Growth1324.Lower.PositiveCircuit

open Growth1324.Lower.PositiveCircuit
