module

public import Growth1324.Upper.Equations.Meaning.Slots
public import Growth1324.Upper.Equations.Meaning.Climb

@[expose] public section

/-! # What the program for the partial sums computes

`partialSums` goes through the numbers t of trees in decreasing order. It takes from the survival values what belongs to
the cuts with more than t trees on the right, tests that nothing becomes negative, and moves the result to the forests
with a new first root over all but t trees. `partialSums_eq` says this for every forest. The guard digit `2^100` keeps a
field from borrowing from the next one. -/

open Finset

namespace Growth1324.Upper

variable {a : ℕ}

/-! ## Fields with a guard digit -/

theorem long_sub {f g : Domino.Forest → ℕ} (h : ∀ F, size F < a → g F ≤ f F) :
    long a f - long a g = long a fun F => f F - g F := by
  have e : long a f = (long a fun F => f F - g F) + long a g := by
    rw [long_add]
    exact long_congr fun F hF => (Nat.sub_add_cancel (h F hF)).symm
  rw [e, Nat.add_sub_cancel]

theorem repeated_long (a v : ℕ) : Table.repeated (first a 0) v = long a fun _ => v := repeated_eq _ _

theorem long_low {f : Domino.Forest → ℕ} (hf : ∀ F, size F < a → f F < 2 ^ 128) :
    long a f &&& Table.repeated (first a 0) (2 ^ 64 - 1) = long a fun F => f F % 2 ^ 64 :=
  and_repeated fun _ hk => hf _ (size_forestAt.2 hk)

/-- A mask that marks some forests. -/
theorem long_marked {f : Domino.Forest → ℕ} (hf : ∀ F, size F < a → f F < 2 ^ 128) (P : Domino.Forest → Prop)
    [DecidablePred P] : (long a f &&& long a fun F => if P F then 2 ^ 64 - 1 else 0) =
      long a fun F => if P F then f F % 2 ^ 64 else 0 := by
  rw [long, long, fields_and (fun _ hk => hf _ (size_forestAt.2 hk)) fun _ _ => by split <;> norm_num]
  refine fields_congr fun k _ => ?_
  beta_reduce
  by_cases h : P (forestAt k)
  · rw [ite_eq_left h, ite_eq_left h]
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  · rw [ite_eq_right h, ite_eq_right h]
    exact Nat.and_zero _

/-- The guard digit stays in a field exactly if nothing becomes negative. -/
theorem guard_iff {f g : Domino.Forest → ℕ} (hf : ∀ F, size F < a → f F < 2 ^ 100) (hg : ∀ F, size F < a → g F < 2 ^ 100) :
    ((long a fun F => g F + 2 ^ 100 - f F) &&& Table.repeated (first a 0) (2 ^ 100)) =
      Table.repeated (first a 0) (2 ^ 100) ↔ ∀ F, size F < a → f F ≤ g F := by
  have e : (long a fun F => g F + 2 ^ 100 - f F) = long a g + Table.repeated (first a 0) (2 ^ 100) - long a f := by
    rw [repeated_long, long_add, long_sub fun F hF => ?_]
    have := hf F hF
    omega
  rw [e, repeated_eq]
  refine (compare_fields 128 (first a 0) 100 (fun k => f (forestAt k)) (fun k => g (forestAt k)) (by norm_num)
    fun k hk => ⟨hf _ (size_forestAt.2 hk), hg _ (size_forestAt.2 hk)⟩).trans ?_
  exact ⟨fun h F hF => by have := h _ (place_lt.2 hF); rwa [forestAt_place] at this,
    fun h k hk => h _ (size_forestAt.2 hk)⟩

theorem guard_mod {x y : ℕ} (hy : y ≤ x) (hx : x < 2 ^ 64) : (x + 2 ^ 100 - y) % 2 ^ 64 = x - y := by
  rw [show x + 2 ^ 100 - y = x - y + 2 ^ 64 * 2 ^ 36 by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-! ## The masks of a level -/

/-- The mask of the forests with more than t trees. -/
def keepAt (t : ℕ) (r : Row) : ℕ := cond (Nat.blt t r.trees) 18446744073709551615 0

/-- For the forests with t + 1 trees: the place of the forest without its first root, counted from 1. -/
def rootAt (t : ℕ) (r : Row) : ℕ := cond (Nat.beq r.trees (Nat.succ t)) (Nat.succ r.pre) 0

/-- The masks of the level for t trees. The moves run once on the field numbers. -/
def marksOK (L : Table.Layout) (K a t : ℕ) : Bool :=
  and (tableIs a 18446744073709551615 (keepAt t) (level L t).keep) (movesOK K a (rootAt t) (level L t).moves)

theorem keep_eq {L : Table.Layout} {K t : ℕ} (ha : a ≤ 10) (test : marksOK L K a t = true) :
    (level L t).keep = long a fun F => if t < trees F then 2 ^ 64 - 1 else 0 := by
  refine (tableIs_spec ha (Bool.and_eq_true_iff.1 test).1).1.trans (long_congr fun F _ => ?_)
  by_cases h : t < trees F
  · have b : Nat.blt t (rowOf F).trees = true := by rw [Nat.blt_eq]; exact h
    rw [keepAt, b, ite_eq_left h]
    rfl
  · have b : Nat.blt t (rowOf F).trees = false := by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact h
    rw [keepAt, b, ite_eq_right h]
    rfl

theorem rootAt_eq (t : ℕ) (F : Domino.Forest) :
    rootAt t (rowOf F) = if trees F = t + 1 then place (unroot F) + 1 else 0 := by
  by_cases h : trees F = t + 1
  · have b : Nat.beq (rowOf F).trees (Nat.succ t) = true := by rw [Nat.beq_eq]; exact h
    rw [rootAt, b, ite_eq_left h]
    rfl
  · have b : Nat.beq (rowOf F).trees (Nat.succ t) = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact h
    rw [rootAt, b, ite_eq_right h]
    rfl

theorem level_moves {L : Table.Layout} {K t : ℕ} (hK : K < 100) (ha : a ≤ 10) (hn : first a 0 ≤ 2 ^ K)
    (test : marksOK L K a t = true) {f : Domino.Forest → ℕ} (hf : ∀ F, size F < a → f F < 2 ^ 128) :
    Table.moveUp (long a f) (level L t).moves 0 =
      long a fun F => if trees F = t + 1 then f (unroot F) % 2 ^ 64 else 0 := by
  refine (moveUp_spec (Bool.and_eq_true_iff.1 test).2 hK ha hn (fun F hF => ?_) hf).trans (long_congr fun F _ => ?_)
  · have := place_unroot_lt hF
    rw [rootAt_eq]
    split <;> omega
  · rw [rootAt_eq]
    by_cases h : trees F = t + 1
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, forestAt_place]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left rfl]

/-! ## The program -/

theorem moveUp_add (x v : ℕ) (l : List (ℕ × ℕ)) : Table.moveUp x l v = v + Table.moveUp x l 0 := by
  induction l generalizing v with
  | nil => rfl
  | cons p l ih =>
    have step : ∀ v, Table.moveUp x (p :: l) v = Table.moveUp x l (v + (x &&& p.1) <<< p.2) := fun _ => rfl
    rw [step, ih, step, ih (0 + _), Nat.zero_add, Nat.add_assoc]

/-- What is taken away for the cuts with more than t trees on the right. `d` belongs to the cut with an empty left part,
and `e j` to the cut with j trees on the right. -/
def gone (d : Domino.Forest → ℕ) (e : ℕ → Domino.Forest → ℕ) (t : ℕ) (F : Domino.Forest) : ℕ :=
  (if t < trees F then d F else 0) + ∑ j ∈ Ioo t (trees F), e j F

theorem sum_Ioo_step (e : ℕ → ℕ) (t T : ℕ) :
    ∑ j ∈ Ioo t T, e j = ∑ j ∈ Ioo (t + 1) T, e j + if t + 1 < T then e (t + 1) else 0 := by
  by_cases h : t + 1 < T
  · have index : Ioo t T = insert (t + 1) (Ioo (t + 1) T) := by
      ext j
      simp only [mem_Ioo, mem_insert]
      omega
    rw [index, sum_insert (by simp), ite_eq_left h, Nat.add_comm]
  · rw [ite_eq_right h, Ioo_eq_empty_of_le (by omega : T ≤ t + 1), sum_empty]
    refine sum_eq_zero fun j hj => ?_
    have := mem_Ioo.1 hj
    omega

theorem partialSums_eq {L : Table.Layout} {y A : ℕ} {z d : Domino.Forest → ℕ} {e : ℕ → Domino.Forest → ℕ}
    (home : ∀ t < L.levels.length, Table.moveHome y (level L t).blocks 0 =
      long a fun F => if t + 1 < trees F then e (t + 1) F else 0)
    (keep : ∀ t < L.levels.length, A &&& (level L t).keep = long a fun F => if t < trees F then d F else 0)
    (small : ∀ t F, size F < a → gone d e t F < 2 ^ 100) (E : ℕ) {pre r : List Table.Level}
    (h : L.levels = pre ++ r) (v g : ℕ) (ok : Bool) :
    let G := fun t => long a fun F => z F + 2 ^ 100 - gone d e t F
    let out := Table.partialSums E y A (long a fun F => z F + 2 ^ 100) r
      (long a fun F => ∑ j ∈ Ioo r.length (trees F), e j F) v g ok
    out.1 = v + ∑ t ∈ range r.length, Table.moveUp (G t) (level L t).moves 0 ∧
      out.2.1 = (if r.length = 0 then g else G 0) ∧
      (out.2.2 = true → ok = true ∧ ∀ t < r.length, G t &&& E = E) := by
  intro G
  induction r generalizing pre v g ok with
  | nil => exact ⟨rfl, rfl, fun h => ⟨h, fun t ht => absurd ht (Nat.not_lt_zero t)⟩⟩
  | cons l r ih =>
    have lt : r.length < L.levels.length := by rw [h, List.length_append, List.length_cons]; omega
    have here : level L r.length = l := level_of_append h
    have home := home _ lt
    have keep := keep _ lt
    rw [here] at home keep
    have sum : (long a fun F => ∑ j ∈ Ioo (l :: r).length (trees F), e j F) + Table.moveHome y l.blocks 0 =
        long a fun F => ∑ j ∈ Ioo r.length (trees F), e j F := by
      rw [home, long_add]
      exact long_congr fun F _ => (sum_Ioo_step (fun j => e j F) r.length (trees F)).symm
    have value : (long a fun F => z F + 2 ^ 100) - (A &&& l.keep) -
        (long a fun F => ∑ j ∈ Ioo r.length (trees F), e j F) = G r.length := by
      have fits := fun F hF => small r.length F hF
      unfold gone at fits
      rw [keep, long_sub fun F hF => by have := fits F hF; omega, long_sub fun F hF => by have := fits F hF; omega]
      exact long_congr fun F _ => Nat.sub_sub _ _ _
    have step : Table.partialSums E y A (long a fun F => z F + 2 ^ 100) (l :: r)
          (long a fun F => ∑ j ∈ Ioo (l :: r).length (trees F), e j F) v g ok =
        Table.partialSums E y A (long a fun F => z F + 2 ^ 100) r
          (long a fun F => ∑ j ∈ Ioo r.length (trees F), e j F) (Table.moveUp (G r.length) l.moves v) (G r.length)
          (and ok (Nat.beq (G r.length &&& E) E)) := by
      rw [← value, ← sum]
      rfl
    obtain ⟨one, two, three⟩ := ih (pre := pre ++ [l]) (by rw [h, List.append_assoc]; rfl)
      (Table.moveUp (G r.length) l.moves v) (G r.length) (and ok (Nat.beq (G r.length &&& E) E))
    simp only [step]
    refine ⟨?_, ?_, fun flag => ?_⟩
    · rw [one, List.length_cons, sum_range_succ, here, moveUp_add]
      omega
    · rw [two, List.length_cons, ite_eq_right (Nat.succ_ne_zero _)]
      by_cases e : r.length = 0
      · rw [ite_eq_left e, e]
      · rw [ite_eq_right e]
    · obtain ⟨now, later⟩ := three flag
      rw [Bool.and_eq_true] at now
      refine ⟨now.1, fun t ht => ?_⟩
      rw [List.length_cons] at ht
      obtain ht | rfl := Nat.lt_succ_iff_lt_or_eq.1 ht
      · exact later t ht
      · exact Nat.eq_of_beq_eq_true now.2

end Growth1324.Upper
