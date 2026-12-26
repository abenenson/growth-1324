import Tests.Upper.Rows.Decode.SyntheticFiles

/-! Accepted synthetic rows, read from bytes. Row 4 is coarse with rank 12, row 5 fine with
rank 14. Each has eight used slots.
The coefficients, the reads and the outputs all go through the decoder.

`coarse_shard` and `fine_shard` are what a shard proves: tables as numerals, listed chunks only,
every other chunk blank. `coarse_row` and `fine_row` give them back for the whole files. -/
namespace Decode.Controls
set_option Elab.async false
set_option maxRecDepth 100000
open P9Leaf (each field used)

noncomputable section

/-! ### Tables -/

theorem coarse_tables : alike true (tablesOf sample true) (tablesL true) = true := by
  decide +kernel
theorem fine_tables : alike false (tablesOf sample false) (tablesL false) = true := by
  decide +kernel

/-! ### Shards -/

/-- The listed chunks of `f`, and 0 for every other one. -/
def onlyF (f : File) (ks : List Nat) : File :=
  ⟨f.n,f.per,fun k => cond (member k ks) (f.chunk k) 0⟩
def only (F : Files) (ks : Nat → List Nat) : Files :=
  ⟨onlyF F.edge (ks 0),onlyF F.gauge (ks 1),onlyF F.start (ks 2),onlyF F.out (ks 3),
    onlyF F.cstart (ks 4),onlyF F.copy (ks 5),onlyF F.label (ks 6),onlyF F.labc (ks 7),
    onlyF F.maps (ks 8)⟩

theorem mem_member {k : Nat} : ∀ {xs : List Nat}, k ∈ xs → member k xs = true
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h => by
      change (Nat.beq x k || member k xs) = true
      rw [Bool.or_eq_true,Nat.beq_eq]
      rcases List.mem_cons.mp h with h | h
      · exact .inl h.symm
      · exact .inr (mem_member h)

theorem shares_only (F : Files) (ks : Nat → List Nat) (tail : ∀ i, 8 < i → ks i = []) :
    Shares F (only F ks) ks := by
  have one (f : File) (xs : List Nat) : ∀ k ∈ xs, f.chunk k = (onlyF f xs).chunk k :=
    fun k hk => by
      change f.chunk k = cond (member k xs) (f.chunk k) 0
      rw [mem_member hk]
      rfl
  constructor
  · intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl
  · intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl
  · intro i
    match i with
    | 0 => exact one F.edge _
    | 1 => exact one F.gauge _
    | 2 => exact one F.start _
    | 3 => exact one F.out _
    | 4 => exact one F.cstart _
    | 5 => exact one F.copy _
    | 6 => exact one F.label _
    | 7 => exact one F.labc _
    | 8 => exact one F.maps _
    | i+9 =>
      rw [tail (i+9) (by omega)]
      exact fun k hk => absurd hk List.not_mem_nil

/-- The chunks of row 4, by file: edge, gauge, start, out, cstart, copy, label, labc, maps. -/
def coarseKs : Nat → List Nat
  | 0 => [0,1,2]
  | 1 => [1]
  | 2 => [0,1]
  | 3 => [1,2,4,5,6]
  | 4 => [0]
  | 5 => [0,1]
  | 7 => [0]
  | _ => []
def fineKs : Nat → List Nat
  | 0 => [0,1,2]
  | 1 => [1]
  | 2 => [0,1]
  | 3 => [0,1,2,3,6,7]
  | 6 => [0,1]
  | _ => []

theorem coarse_shard : shardRow (only sample coarseKs) coarseKs true (tablesL true) 4 = true := by
  decide +kernel
theorem fine_shard : shardRow (only sample fineKs) fineKs false (tablesL false) 5 = true := by
  decide +kernel

/-- Row 4 passes for files satisfying `Shares` with these chunks and having `F.maps = sample.maps`. -/
theorem coarse_any {F : Files} (h : Shares F (only sample coarseKs) coarseKs)
    (e : F.maps = sample.maps) : rowOK F 4 = true :=
  shard_ok h (tables_same e true ▸ alike_iff.mp coarse_tables) coarse_shard
theorem fine_any {F : Files} (h : Shares F (only sample fineKs) fineKs)
    (e : F.maps = sample.maps) : rowOK F 5 = true :=
  shard_ok h (tables_same e false ▸ alike_iff.mp fine_tables) fine_shard

theorem coarse_row : rowOK sample 4 = true :=
  coarse_any (shares_only _ _ fun i hi => match i, hi with | _+9, _ => rfl) rfl
theorem fine_row : rowOK sample 5 = true :=
  fine_any (shares_only _ _ fun i hi => match i, hi with | _+9, _ => rfl) rfl

/-! ### The law and the stored zero vector -/

theorem lawful : each (law sample) 6 = true := by decide +kernel

/-- Slot 2 of row 1 is used and stores zeros. Row 4 reads it. Its word is not 0, and the word of
a missing copy is. -/
theorem zero_stored : used (useE (edge sample 1)) 2 = true ∧ outW sample 1 2 = 0 ∧
    laneE (edge sample 4) 7 = 6919+8*1+2 ∧ (rowsOf sample).out (8*1+2) ≠ 0 ∧
    copied sample 0 2 = false ∧ (rowsOf sample).copy (8*0+2) = 0 := by decide +kernel
end

#print axioms coarse_tables
#print axioms fine_tables
#print axioms coarse_shard
#print axioms fine_shard
#print axioms coarse_row
#print axioms fine_row
#print axioms lawful
#print axioms zero_stored
end Decode.Controls
