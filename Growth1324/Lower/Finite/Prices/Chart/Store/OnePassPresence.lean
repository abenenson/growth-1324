module

public import Growth1324.Lower.Finite.Prices.Chart.Store.StoredCharts

/-! # Presence in one pass, and hints from a bank

`Bank.run` walks over a bank once and accepts it only if its keys are exactly `a, a+1, …` and every pivot
is the last key on its left. Then every key in the range is found (`run_find`). So presence of a whole
table costs one step for each record and not one search.

A hint table holds the index of a code under the word of the code. A hint is never trusted, because
`Grid.cache` compares the code that it finds.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Checker.Direct.Chart

namespace Bank

/-- One past the last key for consecutive keys from `a` with each pivot equal to the last key on its left, else zero. -/
noncomputable def run (t : Bank) : Nat → Nat :=
  Bank.rec (motive := fun _ ↦ Nat → Nat) (fun k _ a ↦ bif Nat.beq k a then Nat.succ a else 0)
    (fun p _ _ l r a ↦ atNat (l a) fun m ↦ bif Nat.beq m (Nat.succ p) then r m else 0) t

theorem run_find {t : Bank} : ∀ {a b : ℕ}, t.run a = b → b ≠ 0 →
    ∀ i, a ≤ i → i < b → ∃ w, t.find i = some w := by
  induction t with
  | slot k w =>
    intro a b h ne i ai ib
    change (bif Nat.beq k a then Nat.succ a else 0) = b at h
    cases e : Nat.beq k a with
    | false =>
      rw [e,Bool.cond_false] at h
      exact absurd h.symm ne
    | true =>
      rw [e,Bool.cond_true] at h
      have ka := Nat.eq_of_beq_eq_true e
      have ki : k = i := by omega
      refine ⟨w,?_⟩
      change (bif Nat.beq k i then some w else none) = some w
      rw [ki,Nat.beq_refl,Bool.cond_true]
  | fork p l r left right =>
    intro a b h ne i ai ib
    change atNat (l.run a) (fun m ↦ bif Nat.beq m (Nat.succ p) then r.run m else 0) = b at h
    rw [atNat_eq] at h
    cases e : Nat.beq (l.run a) (Nat.succ p) with
    | false =>
      rw [e,Bool.cond_false] at h
      exact absurd h.symm ne
    | true =>
      rw [e,Bool.cond_true] at h
      have lp := Nat.eq_of_beq_eq_true e
      change ∃ w, (bif Nat.ble i p then l.find i else r.find i) = some w
      cases c : Nat.ble i p with
      | true =>
        have ip := Nat.le_of_ble_eq_true c
        exact left rfl (by omega) i ai (by omega)
      | false =>
        have pi : ¬ i ≤ p := fun x ↦ by
          rw [Nat.ble_eq.mpr x] at c
          exact Bool.false_ne_true c.symm
        exact right h ne i (by omega) ib

/-- All words of all rows are stored, for a bank with `size` words in each of `height` rows. -/
theorem keeps_run {cells : Bank} {size height i : ℕ} (ok : cells.run 0 = height*size)
    (hi : i < height) : cells.keeps size height i = true := by
  have some : 0 < height := by omega
  simp only [keeps,Bool.and_eq_true,Nat.blt_eq,Grid.every_iff,Option.isSome_iff_exists]
  refine ⟨hi,fun k hk ↦ ?_⟩
  have room : i*size+k < height*size := by
    calc i*size+k < i*size+size := by omega
      _ = (i+1)*size := (Nat.succ_mul i size).symm
      _ ≤ height*size := Nat.mul_le_mul_right size hi
  exact run_find ok (by omega) _ (Nat.zero_le _) room

end Bank

/-! ## Hints -/

/-- The word of a code: base 32, each digit raised by one. -/
def word (p : Code) : Nat := p.foldl (fun n w ↦ Nat.add (Nat.mul 32 n) (Nat.succ w)) 0

/-- The index that a table suggests for a code. A code without a record gets zero. -/
noncomputable def hint (t : Bank) (p : Code) : Nat := atNat (word p) t.get

/-- The hint of every line `a, …, b-1` is its own index. -/
def hintsOk (find : Code → Nat) (key : Nat → Code) (a b : Nat) : Bool :=
  every (b-a) fun i ↦ atNat (Nat.add a i) fun k ↦ Nat.beq (find (key k)) k

theorem hints_of {find : Code → ℕ} {key : ℕ → Code} {a b : ℕ} (ok : hintsOk find key a b = true) :
    ∀ i, a ≤ i → i < b → find (key i) = i := by
  simp only [hintsOk,Grid.every_iff,atNat_eq] at ok
  intro i ai ib
  have x := Nat.eq_of_beq_eq_true (ok (i-a) (by omega))
  rwa [show Nat.add a (i-a) = i from Nat.add_sub_of_le ai] at x

/-- A row and a column with correct hints are read from the grid. -/
theorem cache_hit {g : Grid} {x y : Code → ℕ} {i j : ℕ} (hi : i < g.height) (hj : j < g.breadth)
    (row : x (g.row i).key = i) (col : y (g.col j).key = j) :
    g.cache x y (g.row i).key (g.col j).key = some (g.get i j) := by
  unfold Grid.cache
  rw [row,col,ite_eq_left ⟨hi,hj,rfl,rfl⟩]

end Domino.Checker.Direct.Chart
