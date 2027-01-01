module

public import Growth1324.Lower.PositiveCircuit.Layout
public import Mathlib.Data.Rat.Defs

@[expose] public section

namespace Growth1324.Lower.PositiveCircuit

variable {n : ℕ} {A R : Type}

def Instr.run [Add R] [Mul R] (c : Fraction → R) (x : Fin n → R) (v : A → R) :
    Instr n A → R
  | .input s => x s
  | .lit q => c q
  | .add a b => v a + v b
  | .mul a b => v a * v b

namespace Graph

variable (g : Graph n)

/-- Induct over the wires using only the two immediate operands of each binary gate. -/
theorem inductionWire (P : g.Wire → Prop)
    (load : ∀ i s, g.node i = .input s → P i)
    (lit : ∀ i q, g.node i = .lit q → P i)
    (add : ∀ i a b, g.node i = .add a b → P a → P b → P i)
    (mul : ∀ i a b, g.node i = .mul a b → P a → P b → P i)
    (i : g.Wire) : P i := by
  induction i using (measure (fun i : g.Wire => i.val)).wf.induction with
  | h i ih =>
    have prev (j : Fin i.val) : P (g.embed i j) := ih _ j.isLt
    cases e : g.entry i with
    | input s => exact load i s (by rw [node, e]; rfl)
    | lit q => exact lit i q (by rw [node, e]; rfl)
    | add a b => exact add i _ _ (by rw [node, e]; rfl) (prev a) (prev b)
    | mul a b => exact mul i _ _ (by rw [node, e]; rfl) (prev a) (prev b)

variable [Add R] [Mul R] (c : Fraction → R) (x : Fin n → R)

/-- Each push reads only the vector built up to that point. -/
def table : (k : ℕ) → k ≤ g.layout.size → Vector R k
  | 0, _ => #v[]
  | k + 1, h =>
    let t := table k (Nat.le_of_succ_le h)
    t.push ((g.entry ⟨k, h⟩).run c x fun j => t[j])

def fold (i : g.Wire) : R := (g.table c x g.layout.size le_rfl)[i]

theorem table_stable {m k : ℕ} (hm : m ≤ k) (hk : k ≤ g.layout.size) (j : Fin m) :
    (g.table c x k hk)[j.val]'(j.isLt.trans_le hm) =
      (g.table c x m (hm.trans hk))[j] := by
  induction hm with
  | refl => rfl
  | @step k h ih =>
    have hj := j.isLt.trans_le h
    simpa [table, Vector.getElem_push, hj] using ih (Nat.le_of_succ_le hk)

theorem fold_node (i : g.Wire) :
    g.fold c x i = (g.node i).run c x (g.fold c x) := by
  have last := g.table_stable c x i.isLt le_rfl (Fin.last i.val)
  have earlier (j : Fin i.val) :
      g.fold c x (g.embed i j) = (g.table c x i.val i.isLt.le)[j] :=
    g.table_stable c x i.isLt.le le_rfl j
  change g.fold c x i = (g.table c x (i.val + 1) i.isLt)[i.val] at last
  rw [last, table, node]
  cases g.entry i <;> simp [Instr.map, Instr.run, earlier]

/-- A separately replayed table can be certified by one local equation per address. -/
theorem eq_fold (v : g.Wire → R)
    (hv : ∀ i, v i = (g.node i).run c x v) : v = g.fold c x := by
  funext i
  refine g.inductionWire (fun j => v j = g.fold c x j) ?_ ?_ ?_ ?_ i
  · intro j s h
    rw [hv j, fold_node, h]; rfl
  · intro j q h
    rw [hv j, fold_node, h]; rfl
  · intro j a b h ha hb
    rw [hv j, fold_node, h]
    simp only [Instr.run, ha, hb]
  · intro j a b h ha hb
    rw [hv j, fold_node, h]
    simp only [Instr.run, ha, hb]

end Graph

def Fraction.rat (q : Fraction) : ℚ := q.num / ((q.predDen : ℚ) + 1)

end Growth1324.Lower.PositiveCircuit
