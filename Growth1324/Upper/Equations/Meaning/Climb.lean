module

public import Growth1324.Upper.Equations.Meaning.Moves

@[expose] public section

/-! # Moves under a new first root

The value of a forest without its first root moves to the forest itself. For one size of forests this moves end segments
of the list of all forests, and the kernel tests the masks by one run on the field numbers: `movesOK`. The function
`climb` uses these moves for one size after the other. `stored_spec` says which equations a stored column satisfies: its
values are the values D themselves for an odd state, and follow H = α H' + D for a site. -/

open Finset

namespace Growth1324.Upper

theorem size_unroot (F : Domino.Forest) : size (unroot F) = size F - 1 := by
  cases F with
  | nil => rfl
  | node c f => rw [unroot, size, size_join]; rfl

/-! ## Rounding and single fields -/

/-- Rounding down keeps 64 bits of each field. -/
theorem roundDown_long {a k : ℕ} (hk : k ≤ 64) {f : Domino.Forest → ℕ} (hf : ∀ F, size F < a → f F < 2 ^ 128) :
    Table.roundDown (Table.repeated (first a 0) (2 ^ 64 - 1)) k (long a f) = long a fun F => f F / 2 ^ k % 2 ^ 64 := by
  have room : (2 ^ 64 - 1) * 2 ^ k < 2 ^ 128 :=
    calc (2 ^ 64 - 1) * 2 ^ k ≤ (2 ^ 64 - 1) * 2 ^ 64 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hk)
      _ < 2 ^ 128 := by norm_num
  change (long a f >>> k) &&& Table.repeated (first a 0) (2 ^ 64 - 1) = _
  rw [repeated_eq, long, fields_shift_and k (fun k hk => hf _ (size_forestAt.2 hk)) fun _ _ => room]
  exact fields_congr fun s _ => by rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

/-- The same if nothing is lost. -/
theorem roundDown_exact {a k : ℕ} (hk : k ≤ 64) {f : Domino.Forest → ℕ} (hf : ∀ F, size F < a → f F < 2 ^ 128)
    (small : ∀ F, size F < a → f F / 2 ^ k < 2 ^ 64) :
    Table.roundDown (Table.repeated (first a 0) (2 ^ 64 - 1)) k (long a f) = long a fun F => f F / 2 ^ k :=
  (roundDown_long hk hf).trans (long_congr fun F hF => Nat.mod_eq_of_lt (small F hF))

/-- A number in the field of the empty forest. -/
theorem long_nil {a : ℕ} (h1 : 1 ≤ a) (x : ℕ) : long a (fun F => if F = .nil then x else 0) = x := by
  have pos : 0 < first a 0 := by
    rw [first_zero]
    exact h1.trans (le_length_forests a)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [long, hn, Nat.succ_eq_add_one, fields_cons, forestAt_zero, ite_eq_left rfl,
    fields_congr (g := fun _ => 0) fun k _ => ite_eq_right fun e =>
      Nat.succ_ne_zero k (forestAt_injective (e.trans forestAt_zero.symm)), fields_zero, Nat.mul_zero, Nat.add_zero]

/-! ## The moves -/

/-- The moves `l` bring to each forest the content of the field `e r`, counted from 1, where r is its row. -/
def movesOK (K a : ℕ) (e : Row → ℕ) (l : List (ℕ × ℕ)) : Bool :=
  and (l.all fun p => halfOK (2 ^ K) p.1) (and (homeOK (2 ^ K) (widened (2 ^ K) l) 0)
    (tableIs a (2 ^ K) e (Table.moveHome (counting K) (widened (2 ^ K) l) 0)))

theorem moveUp_spec {K a : ℕ} {e : Row → ℕ} {l : List (ℕ × ℕ)} (test : movesOK K a e l = true) (hK : K < 100)
    (ha : a ≤ 10) (hn : first a 0 ≤ 2 ^ K) (he : ∀ F, size F < a → e (rowOf F) ≤ first a 0) {f : Domino.Forest → ℕ}
    (hf : ∀ F, size F < a → f F < 2 ^ 128) :
    Table.moveUp (long a f) l 0 =
      long a fun F => if e (rowOf F) = 0 then 0 else f (forestAt (e (rowOf F) - 1)) % 2 ^ 64 := by
  simp only [movesOK, Bool.and_eq_true] at test
  obtain ⟨half, home, run⟩ := test
  have small := padded_lt (n := first a 0) (f := fun k => f (forestAt k)) (Nat.two_pow_pos 128) fun k hk =>
    hf _ (size_forestAt.2 hk)
  rw [moveUp_eq half, long, ← fields_padded hn, and_repeated fun k _ => small k]
  refine ((home_moving (moving_zero _) home).table hK ha hn run fun k _ =>
    (Nat.mod_lt _ (Nat.two_pow_pos 64)).trans (by norm_num)).trans (long_congr fun F hF => ?_)
  have le := he F hF
  by_cases h : e (rowOf F) = 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, padded, ite_eq_left (by omega)]

/-- For the forests with m vertices: the place of the forest without its first root, counted from 1. -/
def preAt (m : ℕ) (r : Row) : ℕ := cond (Nat.beq r.size m) (Nat.succ r.pre) 0

theorem preAt_eq (m : ℕ) (F : Domino.Forest) :
    preAt m (rowOf F) = if size F = m then place (unroot F) + 1 else 0 := by
  by_cases h : size F = m
  · have b : Nat.beq (rowOf F).size m = true := by rw [Nat.beq_eq]; exact h
    rw [preAt, b, ite_eq_left h]
    rfl
  · have b : Nat.beq (rowOf F).size m = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact h
    rw [preAt, b, ite_eq_right h]
    rfl

theorem place_unroot_lt {a : ℕ} {F : Domino.Forest} (hF : size F < a) : place (unroot F) < first a 0 :=
  place_lt.2 (by rw [size_unroot]; omega)

/-- The moves for one size after the other, from the size m on. -/
def upsOK (K a : ℕ) : ℕ → List (List (ℕ × ℕ)) → Bool
  | _, [] => true
  | m, l :: r => and (movesOK K a (preAt m) l) (upsOK K a (Nat.succ m) r)

/-! ## From D to H -/

/-- H = α H' + D with the masks to 64 bits, where H' belongs to the forest without its first root. -/
noncomputable def climbed (α : ℕ) (x : Domino.Forest → ℕ) : Domino.Forest → ℕ
  | .nil => x .nil
  | .node c f => x (.node c f) + climbed α x (c.join f) % 2 ^ 64 * α / 2 ^ 26 % 2 ^ 64
termination_by F => size F
decreasing_by simp only [size, size_join]; omega

theorem climbed_eq (α : ℕ) (x : Domino.Forest → ℕ) {F : Domino.Forest} (h : F ≠ .nil) :
    climbed α x F = x F + climbed α x (unroot F) % 2 ^ 64 * α / 2 ^ 26 % 2 ^ 64 := by
  cases F with
  | nil => exact absurd rfl h
  | node c f => rw [climbed, unroot]

theorem climbed_lt {α a : ℕ} {x : Domino.Forest → ℕ} (hx : ∀ F, size F < a → x F < 2 ^ 64) (F : Domino.Forest)
    (hF : size F < a) : climbed α x F < 2 ^ 65 := by
  have := hx F hF
  by_cases h : F = .nil
  · subst h
    rw [climbed]
    omega
  · rw [climbed_eq α x h]
    have := Nat.mod_lt (climbed α x (unroot F) % 2 ^ 64 * α / 2 ^ 26) (Nat.two_pow_pos 64)
    omega

theorem climb_eq {K a α : ℕ} (hK : K < 100) (ha : a ≤ 10) (hn : first a 0 ≤ 2 ^ K) (hα : α ≤ 2 ^ 26)
    {x : Domino.Forest → ℕ} (hx : ∀ F, size F < a → x F < 2 ^ 64) {ups : List (List (ℕ × ℕ))} {m : ℕ} (hm : 0 < m)
    (test : upsOK K a m ups = true) :
    Table.climb (Table.repeated (first a 0) (2 ^ 64 - 1)) α ups
        (long a fun F => if size F < m then climbed α x F else x F) =
      long a fun F => if size F < m + ups.length then climbed α x F else x F := by
  induction ups generalizing m with
  | nil => rfl
  | cons l r ih =>
    simp only [upsOK, Bool.and_eq_true] at test
    obtain ⟨here, rest⟩ := test
    have small : ∀ F, size F < a → (if size F < m then climbed α x F else x F) < 2 ^ 128 := fun F hF => by
      split
      · exact (climbed_lt hx F hF).trans (by norm_num)
      · exact (hx F hF).trans (by norm_num)
    have moved : Table.moveUp (long a fun F => if size F < m then climbed α x F else x F) l 0 =
        long a fun F => if size F = m then climbed α x (unroot F) % 2 ^ 64 else 0 := by
      refine (moveUp_spec here hK ha hn (fun F hF => ?_) small).trans (long_congr fun F _ => ?_)
      · have := place_unroot_lt hF
        rw [preAt_eq]
        split <;> omega
      · rw [preAt_eq]
        by_cases h : size F = m
        · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, forestAt_place,
            ite_eq_left (by rw [size_unroot]; omega)]
        · rw [ite_eq_right h, ite_eq_right h, ite_eq_left rfl]
    have step : Table.climb (Table.repeated (first a 0) (2 ^ 64 - 1)) α (l :: r)
          (long a fun F => if size F < m then climbed α x F else x F) =
        Table.climb (Table.repeated (first a 0) (2 ^ 64 - 1)) α r
          (long a (fun F => if size F < m then climbed α x F else x F) +
            Table.roundDown (Table.repeated (first a 0) (2 ^ 64 - 1)) 26
              (Table.moveUp (long a fun F => if size F < m then climbed α x F else x F) l 0 * α)) := rfl
    have next : long a (fun F => if size F < m then climbed α x F else x F) +
        Table.roundDown (Table.repeated (first a 0) (2 ^ 64 - 1)) 26
          (Table.moveUp (long a fun F => if size F < m then climbed α x F else x F) l 0 * α) =
        long a fun F => if size F < m + 1 then climbed α x F else x F := by
      rw [moved, Nat.mul_comm, long_mul, roundDown_long (by norm_num) fun F _ => ?_, long_add]
      · refine long_congr fun F _ => ?_
        by_cases h : size F = m
        · have ne : F ≠ .nil := by rintro rfl; simp only [size] at h; omega
          rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega), climbed_eq α x ne, Nat.mul_comm α]
        · rw [ite_eq_right h, Nat.mul_zero, Nat.zero_div, Nat.zero_mod, Nat.add_zero]
          by_cases h' : size F < m
          · rw [ite_eq_left h', ite_eq_left (by omega)]
          · rw [ite_eq_right h', ite_eq_right (by omega)]
      · have : (if size F = m then climbed α x (unroot F) % 2 ^ 64 else 0) < 2 ^ 64 := by
          split
          · exact Nat.mod_lt _ (Nat.two_pow_pos 64)
          · exact Nat.two_pow_pos 64
        calc α * (if size F = m then climbed α x (unroot F) % 2 ^ 64 else 0)
            ≤ 2 ^ 26 * 2 ^ 64 := Nat.mul_le_mul hα this.le
          _ < 2 ^ 128 := by norm_num
    rw [step, next, ih (Nat.succ_pos m) rest, List.length_cons]
    refine long_congr fun F _ => ?_
    rw [Nat.succ_eq_add_one, Nat.add_right_comm, Nat.add_assoc]

/-- **The equations of a stored column.** The values y are the values x of D for an odd state. For a site they follow
from x and from the values of the forests without the first root. -/
theorem stored_spec {K a α i : ℕ} (hK : K < 100) (h1 : 1 ≤ a) (ha : a ≤ 10) (hn : first a 0 ≤ 2 ^ K) (hα : α ≤ 2 ^ 26)
    {ups : List (List (ℕ × ℕ))} (test : upsOK K a 1 ups = true) (len : ups.length = a - 1) {x y : Domino.Forest → ℕ}
    (hx : ∀ F, size F < a → x F < 2 ^ 64) (hy : ∀ F, size F < a → y F < 2 ^ 64)
    (e : Table.stored (Table.repeated (first a 0) (2 ^ 64 - 1)) α ups i (long a x) = long a y) :
    (i % 2 ≠ 0 → ∀ F, size F < a → y F = x F) ∧ (i % 2 = 0 → y .nil = x .nil ∧
      ∀ A B, size (.node A B) < a → y (.node A B) = y (A.join B) * α / 2 ^ 26 + x (.node A B)) := by
  have big : ∀ n, n < 2 ^ 64 → n < 2 ^ 128 := fun n h => h.trans (by norm_num)
  constructor
  · intro odd
    have b : Nat.beq (Nat.mod i 2) 0 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact odd
    rw [Table.stored, b, Bool.cond_false] at e
    exact fun F hF => (long_inj (fun F hF => big _ (hx F hF)) (fun F hF => big _ (hy F hF)) e F hF).symm
  · intro even
    have b : Nat.beq (Nat.mod i 2) 0 = true := by rw [Nat.beq_eq]; exact even
    have begin : long a x = long a fun F => if size F < 1 then climbed α x F else x F := by
      refine long_congr fun F _ => ?_
      by_cases h : size F < 1
      · have := trees_le_size F
        obtain rfl : F = .nil := trees_eq_zero.1 (by omega)
        rw [ite_eq_left h, climbed]
      · rw [ite_eq_right h]
    rw [Table.stored, b, Bool.cond_true, begin, climb_eq hK ha hn hα hx one_pos test, len,
      long_congr (g := climbed α x) fun F hF => ite_eq_left (by omega)] at e
    have same := long_inj (fun F hF => (climbed_lt hx F hF).trans (by norm_num)) (fun F hF => big _ (hy F hF)) e
    refine ⟨by rw [← same .nil h1, climbed], fun A B hF => ?_⟩
    have sub : size (A.join B) < a := by rw [size_join]; simp only [size] at hF; omega
    have low := hy _ sub
    have quot : y (A.join B) * α / 2 ^ 26 < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 26)]
      exact (Nat.mul_le_mul_left _ hα).trans_lt (Nat.mul_lt_mul_of_pos_right low (Nat.two_pow_pos 26))
    rw [← same _ hF, climbed, same _ sub, Nat.mod_eq_of_lt low, Nat.mod_eq_of_lt quot, Nat.add_comm]

end Growth1324.Upper
