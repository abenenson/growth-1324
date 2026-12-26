module

public import Growth1324.Lower.Finite.Prices.Layout.Strip
public import Growth1324.Lower.Finite.Prices.Packing.SharedRowsCorrect

/-! # Combining partial chart checks

A tile can read a replacement table. Its retained rows must agree
with the global source, including column zero on all other rows.
Only the immediate dependencies of a row are required. The proof
first removes operand sharing, then compares the actual reads and
joins half-open output intervals in either direction.
-/
@[expose] public section
namespace Domino.Checker.Direct.Chart.Grid

variable {g : Grid} {h : Params} {keep : ℕ → Bool} {a b c d e i j : ℕ}
    {source : ℕ → ℕ → Entry}

/-- A proof of identity on all retained fields, including the empty axis. -/
def Matches (g : Grid) (keep : ℕ → Bool) (source : ℕ → ℕ → Entry) : Prop :=
  ∀ i j, j = 0 ∨ keep i = true → source i j = g.data i j

/-- This proposition refers to global checker cells at their actual output indices. -/
def Region (g : Grid) (h : Params) (a b c d : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → ∀ j, c ≤ j → j < d → g.cell h i j = true

theorem strip_matches (g : Grid) (keep : ℕ → Bool) :
    g.Matches keep (g.strip keep).data := by
  intro i j ok
  rcases ok with rfl|ok
  · simp [strip]
  simp [strip,ok]

namespace Matches

variable (same : g.Matches keep source)
include same

theorem entry (hi : keep i = true) (j : ℕ) :
    ({g with data := source} : Grid).get i j = g.get i j := by
  simp only [get,same i j (.inr hi),same _ 0 (.inl rfl)]

theorem cut_eq (rows : ∀ k ≤ (g.row i).key.length,
    keep ((g.row i).x k) = true ∧ keep ((g.row i).y k) = true) (j v : ℕ) :
    ({g with data := source} : Grid).cut i j v = g.cut i j v := by
  simp only [cut,atNat_eq,xs,ys]
  congr 1
  · apply vector_congr
    intro k hk
    have le : k ≤ (g.row i).key.length := by split at hk <;> omega
    rw [same.entry (rows k le).1]
  · apply vector_congr
    intro k hk
    have le : k ≤ (g.row i).key.length := by split at hk <;> omega
    rw [same.entry (rows k le).2]

theorem cell_eq (own : keep i = true) (rows : ∀ k ≤ (g.row i).key.length,
    keep ((g.row i).x k) = true ∧ keep ((g.row i).y k) = true) (h : Params) (j : ℕ) :
    ({g with data := source} : Grid).cachedCell h i j = g.cell h i j := by
  have sum (n : ℕ) :
      ({g with data := source} : Grid).combine i j n = g.combine i j n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [combine,combine,ih,same.cut_eq rows]
  have prev := same.entry (rows ((g.row i).key.length-1) (Nat.sub_le ..)).1 j
  simp only [cachedCell,sweep_eq,cell,finish,result,same i j (.inr own),sum,prev]

end Matches

/-- Transfer a bounded check on identified fields to the original global table. -/
theorem tile_sound (same : g.Matches keep source) (reads : g.sources keep a b = true)
    (ok : ({g with data := source} : Grid).tile h a b c d = true) :
    g.Region h a b c d := by
  simp only [sources,every_iff,Bool.and_eq_true,Nat.lt_succ_iff] at reads
  simp only [tile,every_iff,atNat_eq] at ok
  intro i ai ib j cj jd
  have x := reads (i-a) (by omega)
  have y := ok (i-a) (by omega) (j-c) (by omega)
  rw [Nat.add_sub_of_le ai] at x y
  rwa [Nat.add_sub_of_le cj,same.cell_eq x.1 x.2] at y

theorem strip_sound (reads : g.sources keep a b = true)
    (ok : (g.strip keep).tile h a b c d = true) : g.Region h a b c d :=
  tile_sound (g.strip_matches keep) reads ok

theorem Region.rows (left : g.Region h a b c d) (right : g.Region h b e c d) :
    g.Region h a e c d := by
  intro i ai ie
  rcases lt_or_ge i b with ib|bi
  · exact left i ai ib
  exact right i bi ie

theorem Region.cols (left : g.Region h a b c d) (right : g.Region h a b d e) :
    g.Region h a b c e := by
  intro i ai ib j cj je
  rcases lt_or_ge j d with jd|dj
  · exact left i ai ib j cj jd
  exact right i ai ib j dj je

/-- Every nonempty row and every column must be covered before leaving the reader. -/
theorem Region.verify (all : g.Region h 1 g.height 0 g.breadth)
    (init : g.header h = true) : g.verify h = true := by
  unfold Grid.verify
  rw [Bool.and_eq_true]
  refine ⟨init,?_⟩
  simp only [every_iff,atNat_eq]
  intro i hi j hj
  exact all (i+1) (by omega) (by omega) j (Nat.zero_le _) hj

end Domino.Checker.Direct.Chart.Grid
