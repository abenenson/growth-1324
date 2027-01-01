module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-!
# Many sums in one number

An entry (i, k) adds k to the account with the number i. `packed w l` adds all entries of the list l in
one natural number that has w bits for each account. If every account stays below 2 ^ w, the number
determines all of them. The order of the entries does not matter.
-/

namespace Growth1324.Lower.ProductRows
open Finset

/-- The sum of the amounts that l adds to the account i. -/
def tally (l : List (ℕ × ℕ)) (i : ℕ) : ℕ := (l.map fun q => if q.1 = i then q.2 else 0).sum

def packed (w : ℕ) (l : List (ℕ × ℕ)) : ℕ := (l.map fun q => q.2 <<< (w * q.1)).sum

theorem tally_append (l r : List (ℕ × ℕ)) (i : ℕ) : tally (l ++ r) i = tally l i + tally r i := by
  simp [tally]

theorem packed_append (w : ℕ) (l r : List (ℕ × ℕ)) : packed w (l ++ r) = packed w l + packed w r := by
  simp [packed]

theorem tally_le_total (l : List (ℕ × ℕ)) (i : ℕ) : tally l i ≤ (l.map Prod.snd).sum := by
  refine List.sum_le_sum fun q _ => ?_
  split
  · exact le_rfl
  · exact Nat.zero_le _

theorem packed_eq_sum (w n : ℕ) (l : List (ℕ × ℕ)) (h : ∀ q ∈ l, q.1 < n) :
    packed w l = ∑ i ∈ range n, tally l i * 2 ^ (w * i) := by
  induction l with
  | nil => simp [packed, tally]
  | cons q l ih =>
    have step (i : ℕ) : tally (q :: l) i = (if q.1 = i then q.2 else 0) + tally l i := by simp [tally]
    have eq : packed w (q :: l) = q.2 <<< (w * q.1) + packed w l := by simp [packed]
    rw [eq, ih fun a m => h a (List.mem_cons_of_mem q m)]
    simp only [step, add_mul, sum_add_distrib, ite_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr (h q List.mem_cons_self)), Nat.shiftLeft_eq]

theorem sum_lt {w : ℕ} {f : ℕ → ℕ} (h : ∀ i, f i < 2 ^ w) (n : ℕ) :
    ∑ i ∈ range n, f i * 2 ^ (w * i) < 2 ^ (w * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_succ, pow_add]
    calc
      _ < 2 ^ (w * n) + f n * 2 ^ (w * n) := Nat.add_lt_add_right ih _
      _ = (f n + 1) * 2 ^ (w * n) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_right _ (h n)
      _ = _ := Nat.mul_comm _ _

theorem field_sum {w : ℕ} {f : ℕ → ℕ} (h : ∀ i, f i < 2 ^ w) {n i : ℕ} (hi : i < n) :
    (∑ j ∈ range n, f j * 2 ^ (w * j)) >>> (w * i) % 2 ^ w = f i := by
  rw [Nat.shiftRight_eq_div_pow]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
      rw [show f (i + d + 1) * 2 ^ (w * (i + d + 1)) = f (i + d + 1) * 2 ^ (w * d) * 2 ^ w * 2 ^ (w * i) by
          ring, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]
      exact ih lt
    · rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (sum_lt h i), Nat.zero_add,
        Nat.mod_eq_of_lt (h i)]

/-- Every account can be read from the packed sum. -/
theorem field_packed {w : ℕ} {l : List (ℕ × ℕ)} (h : ∀ i, tally l i < 2 ^ w) (i : ℕ) :
    packed w l >>> (w * i) % 2 ^ w = tally l i := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ q ∈ l, q.1 < n :=
    ⟨(l.map Prod.fst).sum + 1, fun q m => Nat.lt_succ_of_le (List.single_le_sum (by simp) _
      (List.mem_map_of_mem m))⟩
  rw [packed_eq_sum w (n + i + 1) l fun q m => (hn q m).trans_le (by omega)]
  exact field_sum h (by omega)

/-- Equal packed sums give equal accounts, if every account stays below 2 ^ w. -/
theorem packed_tally {w : ℕ} {l r : List (ℕ × ℕ)} (hl : ∀ i, tally l i < 2 ^ w)
    (hr : ∀ i, tally r i < 2 ^ w) (h : packed w l = packed w r) (i : ℕ) : tally l i = tally r i := by
  rw [← field_packed hl, ← field_packed hr, h]

end Growth1324.Lower.ProductRows

open Growth1324.Lower.ProductRows
