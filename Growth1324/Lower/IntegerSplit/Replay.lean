module

public import Growth1324.Lower.IntegerSplit.Local
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace Growth1324.Lower.IntegerSplit
open PositiveCircuit

structure Data (n : ℕ) where
  scale : ℕ
  loss : ℕ
  x : Fin n → ℕ
  load : Fin n → ℕ

variable {n : ℕ} (g : Graph n) (c : Data n) (z : g.Wire → ℕ)

def setup : Bool :=
  decide (0 < c.scale ∧ ∀ j, 0 < c.x j ∧ c.x j ≤ c.scale ∧ 0 < z (g.output j))

def target : Instr n g.Wire → ℕ
  | .input j => c.x j
  | .lit q => c.scale * q.num / (q.predDen + 1)
  | .add a b => z a + z b
  | .mul a b => z a * z b / c.scale

def forward (xs : List g.Wire) : Bool :=
  xs.all fun i => decide (z i = target g c z (g.node i))

structure State where
  pending : g.Wire → ℕ
  inputs : Fin n → ℕ
  charge : ℕ
  deriving DecidableEq

def seed : State g :=
  ⟨fun i => ∑ j, if g.output j = i then c.load j else 0, fun _ => 0, 0⟩

def bump {m : ℕ} (w : Fin m → ℕ) (i : Fin m) (k : ℕ) (j : Fin m) :=
  w j + if i = j then k else 0

def clear (a : State g) (i : g.Wire) : State g :=
  { a with pending := fun j => if i = j then 0 else a.pending j }

def credit (a : State g) (i : g.Wire) (k : ℕ) : State g :=
  { a with pending := bump a.pending i k }

def send (a : State g) (p v : ℕ) : Instr n g.Wire → State g
  | .input j => { a with inputs := bump a.inputs j p }
  | .lit _ => a
  | .add l r =>
    let k := left p (z l) v
    credit g (credit g { a with charge := a.charge + v } l k) r (p - k)
  | .mul l r => credit g (credit g a l p) r p

def step (i : g.Wire) (a : State g) : Option (State g) :=
  if a.pending i = 0 then some a
  else if z i = 0 then none
  else some (send g z (clear g a i) (a.pending i) (z i) (g.node i))

/-- Lists are in forward order. Consume the tail before the head. -/
def backward : List g.Wire → State g → Option (State g)
  | [], a => some a
  | i :: xs, a => (backward xs a).bind (step g z i)

/-- Integer division by the positive output value rounds down even for a deficit. -/
def gain (p v x : ℕ) : ℤ := (p : ℤ) * ((v : ℤ) - x) / v

def score (b : State g) : ℤ :=
  (∑ j, (gain (c.load j) (z (g.output j)) (c.x j) -
    (c.loss : ℤ) * ((b.inputs j : ℤ) - c.load j))) - b.charge

def finish (b : State g) : Bool :=
  decide ((∀ i, b.pending i = 0) ∧ (∀ j, c.load j ≤ b.inputs j) ∧ 0 < score g c z b)

def order := List.finRange g.layout.size

def check : Bool :=
  setup g c z && forward g c z (order g) &&
    match backward g z (order g) (seed g c) with
    | none => false
    | some b => finish g c z b

def accept (l : Layout n) (d : Data n) (t : Fin l.size → ℕ) : Bool :=
  if h : l.check = true then check ⟨l, h⟩ d t else false

def segment (xs : List g.Wire) (a b : State g) : Bool :=
  forward g c z xs && decide (backward g z xs a = some b)

theorem backward_append (xs ys : List g.Wire) (a : State g) :
    backward g z (xs ++ ys) a =
      (backward g z ys a).bind (backward g z xs) := by
  induction xs with
  | nil => cases h : backward g z ys a <;> simp [backward, h]
  | cons i xs ih => simp only [List.cons_append, backward, ih, Option.bind_assoc]

theorem compose {xs ys : List g.Wire} {a b d : State g}
    (right : segment g c z ys a b = true) (leftPart : segment g c z xs b d = true) :
    segment g c z (xs ++ ys) a d = true := by
  simp only [segment, Bool.and_eq_true, decide_eq_true_eq, forward] at *
  rw [List.all_append, backward_append, right.2]
  exact ⟨by rw [leftPart.1, right.1]; rfl, leftPart.2⟩

theorem assemble {xs : List g.Wire} {b : State g} (hs : setup g c z = true)
    (ho : xs = order g) (h : segment g c z xs (seed g c) b = true)
    (hf : finish g c z b = true) : check g c z = true := by
  subst xs
  simp only [segment, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [check, hs, h.1, h.2, hf]

end Growth1324.Lower.IntegerSplit

open Growth1324.Lower.IntegerSplit
