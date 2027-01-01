module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
## Encoding

All words are unbounded naturals. In order, encode the arity n, the chunk count,
each chunk in list order, then exactly n output addresses in slot order. A chunk
is (start, stop, instruction count, instructions in order). Its interval is
[start, stop), possibly empty. Addresses are global and zero based. Addresses
0 through n-1 are implicit input loads. Further loads are allowed.

Instructions are (0, input slot), (1, numerator, denominator minus one),
(2, left address, right address) and (3, left address, right address).
Reject unknown tags, input slots outside Fin n, missing or trailing words.
After decoding, require Layout.check. No distinctness or reachability test is needed.
-/

namespace Growth1324.Lower.PositiveCircuit

structure Fraction where
  num : ℕ
  predDen : ℕ
  deriving DecidableEq, Repr

inductive Instr (n : ℕ) (A : Type) where
  | input (slot : Fin n)
  | lit (q : Fraction)
  | add (a b : A)
  | mul (a b : A)
  deriving DecidableEq, Repr

variable {n : ℕ}

def Instr.map {A B : Type} (f : A → B) : Instr n A → Instr n B
  | .input s => .input s
  | .lit q => .lit q
  | .add a b => .add (f a) (f b)
  | .mul a b => .mul (f a) (f b)

def Instr.before (k : ℕ) : Instr n ℕ → Bool
  | .input _ | .lit _ => true
  | .add a b | .mul a b => decide (a < k ∧ b < k)

def Instr.link {k : ℕ} (op : Instr n ℕ) (h : op.before k = true) : Instr n (Fin k) :=
  match op with
  | .input s => .input s
  | .lit q => .lit q
  | .add a b =>
    let p : a < k ∧ b < k := of_decide_eq_true h
    .add ⟨a, p.1⟩ ⟨b, p.2⟩
  | .mul a b =>
    let p : a < k ∧ b < k := of_decide_eq_true h
    .mul ⟨a, p.1⟩ ⟨b, p.2⟩

structure Chunk (n : ℕ) where
  start : ℕ
  stop : ℕ
  code : List (Instr n ℕ)
  deriving DecidableEq, Repr

def flatten (cs : List (Chunk n)) := cs.flatMap Chunk.code

def boundaries : ℕ → List (Chunk n) → Bool
  | _, [] => true
  | k, c :: cs =>
    decide (c.start = k ∧ c.stop = k + c.code.length) && boundaries c.stop cs

theorem boundary_at (p : List (Chunk n)) (c : Chunk n) (s : List (Chunk n)) (k : ℕ)
    (h : boundaries k (p ++ c :: s) = true) :
    c.start = k + (flatten p).length ∧ c.stop = c.start + c.code.length := by
  induction p generalizing k with
  | nil =>
    simp only [List.nil_append, boundaries, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [flatten, h.1.1, h.1.2]
  | cons d p ih =>
    simp only [List.cons_append, boundaries, Bool.and_eq_true, decide_eq_true_eq] at h
    have r := ih d.stop h.2
    exact ⟨by simp [r.1, h.1.2, flatten, Nat.add_assoc], r.2⟩

structure Layout (n : ℕ) where
  chunks : List (Chunk n)
  outputs : Vector ℕ n
  deriving DecidableEq, Repr

def Layout.size (l : Layout n) := n + (flatten l.chunks).length

def Layout.raw (l : Layout n) (i : Fin l.size) : Instr n ℕ :=
  if h : i.val < n then .input ⟨i.val, h⟩
  else (flatten l.chunks)[i.val - n]'(by have := i.isLt; unfold size at this; omega)

def Layout.check (l : Layout n) : Bool :=
  boundaries n l.chunks &&
    decide (∀ i : Fin l.size, (l.raw i).before i.val = true) &&
    decide (∀ s : Fin n, l.outputs[s] < l.size)

structure Graph (n : ℕ) where
  layout : Layout n
  checked : layout.check = true

namespace Graph

variable (g : Graph n)

abbrev Wire := Fin g.layout.size

theorem checks :
    (boundaries n g.layout.chunks = true ∧
      ∀ i : g.Wire, (g.layout.raw i).before i.val = true) ∧
      ∀ s : Fin n, g.layout.outputs[s] < g.layout.size := by
  simpa only [Layout.check, Bool.and_eq_true, decide_eq_true_eq] using g.checked

def output (s : Fin n) : g.Wire := ⟨g.layout.outputs[s], g.checks.2 s⟩

theorem output_val (s : Fin n) : (g.output s).val = g.layout.outputs[s] := rfl

def input (s : Fin n) : g.Wire :=
  ⟨s.val, lt_of_lt_of_le s.isLt (Nat.le_add_right _ _)⟩

def entry (i : g.Wire) : Instr n (Fin i.val) :=
  (g.layout.raw i).link (g.checks.1.2 i)

def embed (i : g.Wire) (j : Fin i.val) : g.Wire := ⟨j.val, j.isLt.trans i.isLt⟩

def node (i : g.Wire) : Instr n g.Wire := (g.entry i).map (g.embed i)

theorem node_raw (i : g.Wire) : (g.node i).map Fin.val = g.layout.raw i := by
  suffices ∀ (op : Instr n ℕ) (h : op.before i.val = true),
      ((op.link h).map (g.embed i)).map Fin.val = op from
    this _ (g.checks.1.2 i)
  intro op h
  cases op <;> rfl

theorem node_input (s : Fin n) : g.node (g.input s) = .input s := by
  have h := g.node_raw (g.input s)
  have e : g.layout.raw (g.input s) = .input s := by
    simp [Layout.raw, input, s.isLt]
  rw [e] at h
  cases eq : g.node (g.input s) <;> rw [eq] at h <;> simp [Instr.map] at h ⊢
  exact h

theorem chunk_lookup (p : List (Chunk n)) (c : Chunk n) (s : List (Chunk n))
    (e : g.layout.chunks = p ++ c :: s) (j : Fin c.code.length) :
    c.start = n + (flatten p).length ∧ c.stop = c.start + c.code.length ∧
    ∃ i : g.Wire, i.val = c.start + j.val ∧ (g.node i).map Fin.val = c.code[j] := by
  have h := g.checks.1.1
  rw [e] at h
  obtain ⟨hs, ht⟩ := boundary_at p c s n h
  refine ⟨hs, ht, ⟨c.start + j.val, ?_⟩, rfl, ?_⟩
  · simp only [Layout.size, e, flatten, List.flatMap_append, List.flatMap_cons,
      List.length_append] at *
    omega
  · rw [node_raw]
    have hn : ¬c.start + j.val < n := by omega
    have hd : c.start + j.val - n = (flatten p).length + j.val := by omega
    simp only [Layout.raw, dite_eq_right hn, hd, e, flatten, List.flatMap_append, List.flatMap_cons]
    rw [List.getElem_append_right (by omega)]
    simp [List.getElem_append_left, j.isLt]

end Graph
end Growth1324.Lower.PositiveCircuit
