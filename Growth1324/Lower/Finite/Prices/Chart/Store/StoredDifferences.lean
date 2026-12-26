module

public import Growth1324.Lower.Finite.Prices.Chart.Tails.Statements
public import Growth1324.Lower.Finite.Prices.Chart.Tails.TailWalk

/-! # The stored differences of a chart add up along the prefixes

A store keeps totals and takes each increment as a difference to the prefix row. Row zero is read from
column zero, so its totals agree with the stored ones only under `RowZero`. If the stored totals do not
decrease along the prefixes, no difference is cut off at zero and the climb is exact.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Checker.Direct.Chart.Whole

/-! ## The entries of a store -/

theorem data_total (s : Store) (row : ℕ → Line) (i j : ℕ) :
    (s.data row i j).total = s.total i j := by
  cases i <;> rfl

theorem data_last (s : Store) (row : ℕ → Line) {i : ℕ} (j : ℕ) (ne : i ≠ 0) :
    (s.data row i j).last =
      ⟨(s.total i j).lo-(s.total ((row i).x ((row i).key.length-1)) j).lo,
        (s.total i j).hi-(s.total ((row i).x ((row i).key.length-1)) j).hi⟩ := by
  rw [← atNat_eq ((row i).x ((row i).key.length-1)) (fun k ↦ s.total k j)]
  cases i with
  | zero => exact absurd rfl ne
  | succ n => rfl

/-- Row zero is read from column zero. -/
theorem get_zero (g : Grid) (j : ℕ) : (g.get 0 j).total = (g.data (g.axis j) 0).total := rfl

theorem total_zero (s : Store) (i : ℕ) : s.total i 0 = box (s.zero i) := rfl

theorem last_eq (g : Grid) (s : Store) {i : ℕ} (j : ℕ) (ne : i ≠ 0) :
    ((s.on g).get i j).last =
      ⟨(s.total i j).lo-(s.total ((g.row i).x ((g.row i).key.length-1)) j).lo,
        (s.total i j).hi-(s.total ((g.row i).x ((g.row i).key.length-1)) j).hi⟩ := by
  rw [Grid.get_pos ne]
  exact data_last s g.row j ne

/-! ## Row zero and the stored differences -/

theorem store_total : StoreTotal := by
  intro g s zero i j hj
  by_cases ne : i = 0
  · rw [ne,get_zero,zero j hj]
    exact (data_total s g.row (g.axis j) 0).trans (total_zero s (g.axis j))
  · rw [Grid.get_pos ne]
    exact data_total s g.row i j

theorem store_last : StoreLast := by
  intro g s i j ne
  exact last_eq g s j ne

theorem store_climb : StoreClimb := by
  intro g s i zero fits order p hp k hk r hr
  have link := fits.chain k hk
  have ne : (g.row i).x (k+1) ≠ 0 := by
    intro z
    have len := link.1
    rw [z,fits.empty] at len
    exact Nat.succ_ne_zero k len.symm
  have now := store_total g s zero ((g.row i).x k) r hr
  have next := store_total g s zero ((g.row i).x (k+1)) r hr
  have last := last_eq g s r ne
  rw [link.1,Nat.add_sub_cancel,link.2] at last
  change p ((s.on g).get ((g.row i).x k) r).total + p ((s.on g).get ((g.row i).x (k+1)) r).last =
    p ((s.on g).get ((g.row i).x (k+1)) r).total
  rw [now,next,last]
  rcases hp with rfl|rfl
  · exact Nat.add_sub_of_le (order k hk r hr).1
  · exact Nat.add_sub_of_le (order k hk r hr).2

end Domino.Checker.Direct.Chart.Whole
