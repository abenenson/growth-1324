module

public import Growth1324.Lower.RoundedParents.Children

@[expose] public section

/-! Positions in an expanded shuffle and their original run indices. -/
namespace Growth1324.Lower.RoundedParents
open BlockRenewal

/-- Index of the run containing a position, with the end cut as default. -/
def runAt : Runs → ℕ → ℕ
  | [], _ => 0
  | (_,k) :: d, i => if i ≤ k then 0 else runAt d (i - (k+1)) + 1

theorem run_mono (d : Runs) : Monotone (runAt d) := by
  induction d with
  | nil => exact fun _ _ _ => le_rfl
  | cons r d ih =>
    obtain ⟨x,k⟩ := r
    intro i j h
    rw [runAt, runAt]
    split
    · exact Nat.zero_le _
    · rw [ite_eq_right (by omega)]
      exact Nat.succ_le_succ (ih (Nat.sub_le_sub_right h _))

theorem run_bit {d : Runs} {i : ℕ} {x : Bool} (h : (expand d)[i]? = some x) :
    (bits d)[runAt d i]? = some x := by
  induction d generalizing i with
  | nil => contradiction
  | cons r d ih =>
    obtain ⟨y,k⟩ := r
    change (List.replicate (k+1) y ++ expand d)[i]? = some x at h
    rw [runAt]
    split
    next le =>
      rw [List.getElem?_append_left (by simp [le])] at h
      change some y = some x
      simpa [le] using h
    next gt =>
      rw [List.getElem?_append_right (by simp; omega), List.length_replicate] at h
      exact ih h

theorem run_lt {d : Runs} {i j : ℕ} {x y : Bool} (a : (expand d)[i]? = some x)
    (b : (expand d)[j]? = some y) (lt : i < j) (ne : x ≠ y) :
    runAt d i < runAt d j := by
  refine lt_of_le_of_ne (run_mono d lt.le) ?_
  intro e
  have f := run_bit a
  rw [e, run_bit b] at f
  exact ne (Option.some.inj f.symm)

/-- In particular all four positions of a true forbidden nesting survive
as distinct, strictly ordered run indices, including across block joins. -/
theorem alternating_runs {d : Runs} {i j k l : ℕ}
    (a : (expand d)[i]? = some false) (b : (expand d)[j]? = some true)
    (c : (expand d)[k]? = some false) (e : (expand d)[l]? = some true)
    (ij : i < j) (jk : j < k) (kl : k < l) :
    runAt d i < runAt d j ∧ runAt d j < runAt d k ∧ runAt d k < runAt d l :=
  ⟨run_lt a b ij (by decide), run_lt b c jk (by decide), run_lt c e kl (by decide)⟩

end Growth1324.Lower.RoundedParents
