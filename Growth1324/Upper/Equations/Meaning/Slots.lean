module

public import Growth1324.Upper.Equations.Meaning.Moves

@[expose] public section

/-! # Where the products of the cuts stand

One multiplication gives all products V(I) · W(J) for the left parts I with a vertices. They are written one after
another, and `look` says which pair (I, J) belongs to a place. A network and block moves bring each product to its
forest. The kernel runs both once on the field numbers and compares the result with the table of the forests: this is
`levelOK`, one test for each number of trees in J. A wrong mask makes the test fail.

`level_sum` is the result for one number of trees, and **`cutSum_eq` says that `cutSum` gives every forest the sum over
all its cuts**. -/

open Finset

namespace Growth1324.Upper

/-! ## The places of the products -/

/-- For each size of the left part, from one vertex on: the place of the first forest of this size, how many there are,
and how many nonempty right parts are possible, if all forests have at most `top` vertices. -/
def shape (top : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (Nat.sub top 1)).map fun m => (start (Nat.succ m) 0,
    Nat.sub (start (Nat.succ (Nat.succ m)) 0) (start (Nat.succ m) 0), Nat.sub (start (Nat.sub top m) 0) 1)

/-- How many products there are. -/
def total : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | p :: r => Nat.add (Nat.mul p.2.1 p.2.2) (total r)

/-- The places of the two parts whose product stands in the field `s`. -/
def look : List (ℕ × ℕ × ℕ) → ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | p :: r, s => cond (Nat.blt s (Nat.mul p.2.1 p.2.2)) (Nat.add p.1 (Nat.div s p.2.2), Nat.succ (Nat.mod s p.2.2))
      (look r (Nat.sub s (Nat.mul p.2.1 p.2.2)))

/-- The place of the left part, in the first field of its products. The other fields are empty. -/
def heads : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | p :: r, s => cond (Nat.blt s (Nat.mul p.2.1 p.2.2))
      (cond (Nat.beq (Nat.mod s p.2.2) 0) (Nat.add p.1 (Nat.div s p.2.2)) 0)
      (heads r (Nat.sub s (Nat.mul p.2.1 p.2.2)))

/-- All numbers `heads` as one long number. -/
def headsLong : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | p :: r => Nat.add (packFast (Nat.succ (Nat.log2 p.2.1)) (Nat.mul 128 p.2.2)
      ((List.range p.2.1).map fun i => Nat.add p.1 i))
      (Nat.shiftLeft (headsLong r) (Nat.mul 128 (Nat.mul p.2.1 p.2.2)))

/-- The masks of the left and right parts, from the field `b` on. -/
def partsOK : ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | _, [], [] => true
  | b, p :: r, m :: l => and (and (and (Nat.blt 0 p.1) (Nat.blt 0 p.2.2))
      (and (Nat.beq m.1 (Nat.shiftLeft (Table.repeated (Nat.mul p.2.1 p.2.2) 18446744073709551615) (Nat.mul 128 b)))
        (Nat.beq m.2 (Table.repeated p.2.2 18446744073709551615))))
      (partsOK (Nat.add b (Nat.mul p.2.1 p.2.2)) r l)
  | _, _, _ => false

theorem look_here {p : ℕ × ℕ × ℕ} {r : List (ℕ × ℕ × ℕ)} {s : ℕ} (h : s < p.2.1 * p.2.2) :
    look (p :: r) s = (p.1 + s / p.2.2, s % p.2.2 + 1) := by
  have b : Nat.blt s (Nat.mul p.2.1 p.2.2) = true := by rw [Nat.blt_eq]; exact h
  rw [look, b]
  rfl

theorem look_next (p : ℕ × ℕ × ℕ) (r : List (ℕ × ℕ × ℕ)) (s : ℕ) :
    look (p :: r) (p.2.1 * p.2.2 + s) = look r s := by
  have b : Nat.blt (p.2.1 * p.2.2 + s) (Nat.mul p.2.1 p.2.2) = false := by
    rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]
    exact Nat.not_lt.2 (Nat.le_add_right _ _)
  rw [look, b]
  exact congrArg (look r) (Nat.add_sub_cancel_left _ _)

theorem heads_here {p : ℕ × ℕ × ℕ} {r : List (ℕ × ℕ × ℕ)} {s : ℕ} (h : s < p.2.1 * p.2.2) :
    heads (p :: r) s = if s % p.2.2 = 0 then p.1 + s / p.2.2 else 0 := by
  have b : Nat.blt s (Nat.mul p.2.1 p.2.2) = true := by rw [Nat.blt_eq]; exact h
  rw [heads, b, Bool.cond_true]
  by_cases e : s % p.2.2 = 0
  · have c : Nat.beq (Nat.mod s p.2.2) 0 = true := by rw [Nat.beq_eq]; exact e
    rw [c, ite_eq_left e]
    rfl
  · have c : Nat.beq (Nat.mod s p.2.2) 0 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact e
    rw [c, ite_eq_right e]
    rfl

theorem heads_next (p : ℕ × ℕ × ℕ) (r : List (ℕ × ℕ × ℕ)) (s : ℕ) :
    heads (p :: r) (p.2.1 * p.2.2 + s) = heads r s := by
  have b : Nat.blt (p.2.1 * p.2.2 + s) (Nat.mul p.2.1 p.2.2) = false := by
    rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]
    exact Nat.not_lt.2 (Nat.le_add_right _ _)
  rw [heads, b]
  exact congrArg (heads r) (Nat.add_sub_cancel_left _ _)

/-- Fields of `w` times the length are fields with gaps. -/
theorem fields_spaced {w : ℕ} (hw : 0 < w) (g : ℕ → ℕ) (c : ℕ) :
    fields (128 * w) g c = fields 128 (fun s => if s % w = 0 then g (s / w) else 0) (c * w) := by
  have one : fields 128 (fun j => if j = 0 then 1 else 0) w = 1 := by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    rw [Nat.succ_eq_add_one, fields_cons, fields_congr (g := fun _ => 0) fun k _ => by simp, fields_zero]
    simp
  have e := pair_product 128 c w g (fun j => if j = 0 then 1 else 0) hw
  rw [one, Nat.mul_one] at e
  rw [e]
  refine fields_congr fun s _ => ?_
  by_cases h : s % w = 0 <;> simp [h]

theorem headsLong_eq {sh : List (ℕ × ℕ × ℕ)} (pos : ∀ p ∈ sh, 0 < p.2.2) :
    headsLong sh = fields 128 (heads sh) (total sh) := by
  induction sh with
  | nil => simp [headsLong, total, fields]
  | cons p r ih =>
    have ih := ih fun q hq => pos q (List.mem_cons_of_mem _ hq)
    change packFast _ (128 * p.2.2) ((List.range p.2.1).map fun i => p.1 + i) +
      headsLong r <<< (128 * (p.2.1 * p.2.2)) = fields 128 _ (p.2.1 * p.2.2 + total r)
    rw [packFast_eq, pack_range, fields_spaced (pos p List.mem_cons_self), fields_split, ih, Nat.shiftLeft_eq,
      Nat.mul_comm (fields _ _ _), fields_congr fun s hs => (heads_here (r := r) hs).symm]
    exact congrArg (fun e => _ + 2 ^ (128 * (p.2.1 * p.2.2)) * e) (fields_congr fun s _ => (heads_next p r s).symm)

theorem heads_le {sh : List (ℕ × ℕ × ℕ)} {n : ℕ} (h : ∀ p ∈ sh, p.1 + p.2.1 ≤ n + 1) {s : ℕ} (hs : s < total sh) :
    heads sh s ≤ n := by
  induction sh generalizing s with
  | nil => exact Nat.zero_le _
  | cons p r ih =>
    by_cases here : s < p.2.1 * p.2.2
    · rw [heads_here here]
      have := h p List.mem_cons_self
      have := Nat.div_lt_of_lt_mul (Nat.mul_comm p.2.1 _ ▸ here)
      split <;> omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 here)
      rw [heads_next]
      refine ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) ?_
      exact Nat.lt_of_add_lt_add_left (n := p.2.1 * p.2.2) hs

theorem look_le {sh : List (ℕ × ℕ × ℕ)} {n : ℕ} (h : ∀ p ∈ sh, p.1 + p.2.1 ≤ n + 1 ∧ p.2.2 ≤ n) (s : ℕ) :
    (look sh s).1 ≤ n ∧ (look sh s).2 ≤ n := by
  induction sh generalizing s with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | cons p r ih =>
    by_cases here : s < p.2.1 * p.2.2
    · rw [look_here here]
      have := h p List.mem_cons_self
      have a := Nat.div_lt_of_lt_mul (Nat.mul_comm p.2.1 _ ▸ here)
      have b := Nat.mod_lt s (Nat.pos_of_lt_mul_left here)
      dsimp only
      omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 here)
      rw [look_next]
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) d

/-! ## All products at once -/

/-- The `m` fields from the field `b` on. -/
theorem and_window {N b m : ℕ} (h : b + m ≤ N) {S : ℕ → ℕ} (hS : ∀ s < N, S s < 2 ^ 64) :
    fields 128 S N &&& (Table.repeated m (2 ^ 64 - 1) <<< (128 * b)) =
      2 ^ (128 * b) * fields 128 (fun s => S (b + s)) m := by
  have room : m + b ≤ N := by omega
  rw [repeated_eq, move_fields, ← fields_padded room,
    fields_and (fun s hs => (hS s hs).trans (by norm_num)) fun s _ => padded_lt (Nat.two_pow_pos _) (fun k _ => by
      split <;> norm_num) s,
    Nat.mul_comm, ← Nat.shiftLeft_eq, move_fields, ← fields_padded room]
  refine fields_congr fun s hs => ?_
  unfold padded
  by_cases a : s < m + b
  · by_cases c : s < b
    · simp [a, c]
    · simp only [a, c, ite_true, ite_false]
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hS s hs), Nat.add_sub_cancel' (not_lt.1 c)]
  · simp [a]

theorem and_low {n m : ℕ} (h : m ≤ n) {V : ℕ → ℕ} (hV : ∀ s < n, V s < 2 ^ 64) :
    fields 128 V n &&& Table.repeated m (2 ^ 64 - 1) = fields 128 V m := by
  have := and_window (b := 0) (m := m) (by omega) hV
  simpa using this

theorem products_eq {N n : ℕ} {S u v : ℕ → ℕ} (hS : ∀ s < N, S s < 2 ^ 64) (hu : ∀ k < n, u (k + 1) < 2 ^ 64)
    {sh : List (ℕ × ℕ × ℕ)} {parts : List (ℕ × ℕ)} {b : ℕ} (test : partsOK b sh parts = true)
    (width : ∀ p ∈ sh, p.2.2 ≤ n) (room : b + total sh ≤ N)
    (content : ∀ s < total sh, S (b + s) = if heads sh s = 0 then 0 else v (heads sh s)) (z : ℕ) :
    Table.products (fields 128 (fun k => u (k + 1)) n) (fields 128 S N) parts z =
      z + 2 ^ (128 * b) * fields 128 (fun s => v (look sh s).1 * u (look sh s).2) (total sh) := by
  induction sh generalizing parts b z with
  | nil =>
    cases parts with
    | nil => simp [Table.products, total, fields]
    | cons m l => cases test
  | cons p r ih =>
    cases parts with
    | nil => cases test
    | cons m l =>
      simp only [partsOK, Bool.and_eq_true, Nat.blt_eq] at test
      obtain ⟨⟨⟨posf, posw⟩, hI, hJ⟩, test⟩ := test
      have hI : m.1 = Table.repeated (p.2.1 * p.2.2) (2 ^ 64 - 1) <<< (128 * b) := Nat.eq_of_beq_eq_true hI
      have hJ : m.2 = Table.repeated p.2.2 (2 ^ 64 - 1) := Nat.eq_of_beq_eq_true hJ
      have test : partsOK (b + p.2.1 * p.2.2) r l = true := test
      have size : total (p :: r) = p.2.1 * p.2.2 + total r := rfl
      rw [size] at room content ⊢
      have left : fields 128 S N &&& m.1 = 2 ^ (128 * b) * fields (128 * p.2.2) (fun i => v (p.1 + i)) p.2.1 := by
        rw [hI, and_window (by omega) hS, fields_spaced posw]
        refine congrArg (2 ^ (128 * b) * ·) (fields_congr fun s hs => ?_)
        rw [content s (by omega), heads_here hs]
        by_cases e : s % p.2.2 = 0
        · rw [ite_eq_left e, ite_eq_left e, ite_eq_right (Nat.add_pos_left posf _).ne']
        · rw [ite_eq_right e, ite_eq_right e, ite_eq_left rfl]
      have right : fields 128 (fun k => u (k + 1)) n &&& m.2 = fields 128 (fun k => u (k + 1)) p.2.2 := by
        rw [hJ, and_low (width p List.mem_cons_self) hu]
      have step : Table.products (fields 128 (fun k => u (k + 1)) n) (fields 128 S N) (m :: l) z =
          Table.products (fields 128 (fun k => u (k + 1)) n) (fields 128 S N) l
            (z + (fields 128 S N &&& m.1) * (fields 128 (fun k => u (k + 1)) n &&& m.2)) := rfl
      have next : ∀ s < total r, S (b + p.2.1 * p.2.2 + s) = if heads r s = 0 then 0 else v (heads r s) := by
        intro s hs
        rw [Nat.add_assoc, content _ (by omega), heads_next]
      rw [step, ih test (fun q hq => width q (List.mem_cons_of_mem _ hq)) (by omega) next, left, right, Nat.mul_assoc,
        pair_product 128 p.2.1 p.2.2 _ _ posw, fields_split, Nat.mul_add, Nat.add_assoc, Nat.mul_add, pow_add,
        Nat.mul_assoc]
      congr 3
      · exact fields_congr fun s hs => by rw [look_here hs]
      · exact congrArg _ (fields_congr fun s _ => by rw [look_next])

/-! ## The tests of a layout -/

/-- How many forests have fewer than `a` vertices, for `a` from 1 to 10. -/
def count (a : ℕ) : ℕ := start (Nat.sub a 1) a

theorem count_eq {a : ℕ} (h1 : 1 ≤ a) (ha : a ≤ 10) : first a 0 = count a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rw [first_succ_zero, ← start_eq (by omega) le_rfl]
  rfl

/-- The tests of the copies, of the masks for the products and of the network, for forests with fewer than `a` vertices
and `2^K` fields. The copies run once on the field numbers. -/
def layoutOK (L : Table.Layout) (K a : ℕ) : Bool :=
  let sh := shape (Nat.sub a 1)
  and (and (and (L.copies.all (copyOK (2 ^ K))) (Nat.beq (Table.stretch L.copies (counting K)) (headsLong sh)))
      (and (partsOK 0 sh L.parts) (L.network.all (swapOK (2 ^ K)))))
    (and (and (Nat.ble (total sh) (2 ^ K)) (Nat.ble (count a) (2 ^ K)))
      (and (sh.all fun p => and (Nat.blt (Nat.add p.1 p.2.1) (Nat.succ (count a))) (Nat.blt p.2.2 (count a)))
        (Nat.beq L.levels.length (Nat.sub a 1))))

/-- The masks that belong to a right part with t + 1 trees. -/
def level (L : Table.Layout) (t : ℕ) : Table.Level :=
  L.levels.getD (Nat.sub (Nat.sub L.levels.length 1) t) ⟨[], 0, []⟩

/-- The place of the first product with the left part at the place i and with a vertices. -/
def slotOf : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | p :: r, a, i => cond (Nat.ble a 1) (Nat.mul (Nat.sub i p.1) p.2.2)
      (Nat.add (Nat.mul p.2.1 p.2.2) (slotOf r (Nat.sub a 1) i))

/-- The number of the field, counted from 1, with the product for the cut with t + 1 trees on the right. It is 0 if one
part is empty. -/
def slotNumber (sh : List (ℕ × ℕ × ℕ)) (t : ℕ) (r : Row) : ℕ :=
  cond (Nat.blt (Nat.succ t) r.trees)
    (let c := r.cuts.getD (Nat.sub r.trees (Nat.succ t)) (0, 0, 0)
    Nat.add (slotOf sh c.2.1 c.1) c.2.2) 0

/-- This field belongs to the two parts of the cut. -/
def slotOK (sh : List (ℕ × ℕ × ℕ)) (t : ℕ) (r : Row) : Bool :=
  cond (Nat.blt (Nat.succ t) r.trees)
    (let c := r.cuts.getD (Nat.sub r.trees (Nat.succ t)) (0, 0, 0)
    let s := slotNumber sh t r
    let x := look sh (Nat.sub s 1)
    and (and (Nat.blt 0 s) (Nat.ble s (total sh))) (and (Nat.beq x.1 c.1) (Nat.beq x.2 c.2.2))) true

/-- The network and the block moves for right parts with t + 1 trees. They run once on the field numbers. -/
def levelOK (L : Table.Layout) (K a t : ℕ) : Bool :=
  let sh := shape (Nat.sub a 1)
  and (homeOK (2 ^ K) (level L t).blocks 0)
    (and (tableIs a (2 ^ K) (slotNumber sh t)
        (Table.moveHome (Table.route L.network (counting K)) (level L t).blocks 0))
      ((table a).all (slotOK sh t)))

/-- What the tests of the layout say. -/
structure LayoutSpec (L : Table.Layout) (K a : ℕ) : Prop where
  copies : Moving (2 ^ K) (Table.stretch L.copies)
  stretched : Table.stretch L.copies (counting K) =
    fields 128 (heads (shape (a - 1))) (total (shape (a - 1)))
  parts : partsOK 0 (shape (a - 1)) L.parts = true
  network : Moving (2 ^ K) (Table.route L.network)
  total_le : total (shape (a - 1)) ≤ 2 ^ K
  count_le : first a 0 ≤ 2 ^ K
  bounds : ∀ p ∈ shape (a - 1), p.1 + p.2.1 ≤ first a 0 ∧ p.2.2 < first a 0
  length : L.levels.length = a - 1

theorem partsOK_pos {b : ℕ} {sh : List (ℕ × ℕ × ℕ)} {parts : List (ℕ × ℕ)} (h : partsOK b sh parts = true) :
    ∀ p ∈ sh, 0 < p.2.2 := by
  induction sh generalizing parts b with
  | nil => intro p hp; cases hp
  | cons q r ih =>
    cases parts with
    | nil => cases h
    | cons m l =>
      simp only [partsOK, Bool.and_eq_true, Nat.blt_eq] at h
      intro p hp
      obtain rfl | hp := List.mem_cons.1 hp
      · exact h.1.1.2
      · exact ih h.2 p hp

theorem layout_spec {L : Table.Layout} {K a : ℕ} (h1 : 1 ≤ a) (ha : a ≤ 10) (h : layoutOK L K a = true) :
    LayoutSpec L K a := by
  simp only [layoutOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨copies, run⟩, parts, net⟩, ⟨tot, cnt⟩, bounds, len⟩ := h
  refine ⟨stretch_moving copies, ?_, parts, route_moving net, Nat.le_of_ble_eq_true tot, ?_, fun p hp => ?_,
    Nat.eq_of_beq_eq_true len⟩
  · exact (Nat.eq_of_beq_eq_true run).trans (headsLong_eq (partsOK_pos parts))
  · rw [count_eq h1 ha]
    exact Nat.le_of_ble_eq_true cnt
  · have := List.all_eq_true.1 bounds p hp
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at this
    rw [count_eq h1 ha]
    exact ⟨Nat.lt_succ_iff.1 this.1, this.2⟩

/-! ## The products for a list of terms -/

/-- The three long numbers of each term: a column for the left part, the same one stretched, and a column for the right
part. -/
noncomputable def terms (L : Table.Layout) (a : ℕ) (us : List ((Domino.Forest → ℕ) × (Domino.Forest → ℕ))) :
    List (ℕ × ℕ × ℕ) := us.map fun u => (long a u.1, Table.spread L (long a u.1), long a u.2)

/-- The sum of the products V(I) · W(J) over the terms. -/
def pairSum (us : List ((Domino.Forest → ℕ) × (Domino.Forest → ℕ))) (I J : Domino.Forest) : ℕ :=
  (us.map fun u => u.1 I * u.2 J).sum

/-- All values have at most 64 bits. -/
def Short (a : ℕ) (us : List ((Domino.Forest → ℕ) × (Domino.Forest → ℕ))) : Prop :=
  ∀ u ∈ us, ∀ F, size F < a → u.1 F < 2 ^ 64 ∧ u.2 F < 2 ^ 64

variable {L : Table.Layout} {K a : ℕ}

theorem first_pos (h1 : 1 ≤ a) : 0 < first a 0 := by
  rw [first_zero]
  exact h1.trans (le_length_forests a)

/-- A long number without its first field. -/
theorem long_tail (h1 : 1 ≤ a) {f : Domino.Forest → ℕ} (hf : ∀ F, size F < a → f F < 2 ^ 128) :
    long a f >>> 128 = fields 128 (fun k => f (forestAt (k + 1))) (first a 0 - 1) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (first_pos h1).ne'
  have zero := hf _ (size_forestAt.2 (first_pos h1))
  rw [long, hn, Nat.succ_eq_add_one, fields_cons, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt zero, Nat.zero_add, Nat.add_sub_cancel]

theorem spread_eq (hL : LayoutSpec L K a) (hK : K < 100) (h1 : 1 ≤ a) {f : Domino.Forest → ℕ}
    (hf : ∀ F, size F < a → f F < 2 ^ 64) : Table.spread L (long a f) = fields 128 (fun s =>
      if heads (shape (a - 1)) s = 0 then 0 else f (forestAt (heads (shape (a - 1)) s))) (total (shape (a - 1))) := by
  have pos := first_pos h1
  have le := hL.count_le
  have hd : ∀ s < total (shape (a - 1)), heads (shape (a - 1)) s ≤ first a 0 - 1 := fun s hs =>
    heads_le (fun p hp => by have := (hL.bounds p hp).1; omega) hs
  have big : ∀ F, size F < a → f F < 2 ^ 128 := fun F hF => (hf F hF).trans (by norm_num)
  change Table.stretch L.copies (long a f >>> 128) = _
  rw [long_tail h1 big, ← fields_padded (N := 2 ^ K) (by omega),
    hL.copies.apply hK hL.total_le (fun s hs => (hd s hs).trans (by omega)) hL.stretched fun k _ =>
      padded_lt (Nat.two_pow_pos _) (fun k hk => big _ (size_forestAt.2 (by omega))) k]
  refine fields_congr fun s hs => ?_
  by_cases e : heads (shape (a - 1)) s = 0
  · rw [ite_eq_left e, ite_eq_left e]
  · have := hd s hs
    rw [ite_eq_right e, ite_eq_right e, padded, ite_eq_left (by omega), Nat.sub_add_cancel (by omega)]

theorem innerCuts_eq (hL : LayoutSpec L K a) (hK : K < 100) (h1 : 1 ≤ a)
    {us : List ((Domino.Forest → ℕ) × (Domino.Forest → ℕ))} (short : Short a us) (z : ℕ) :
    Table.innerCuts L (terms L a us) z = z + fields 128 (fun s =>
      pairSum us (forestAt (look (shape (a - 1)) s).1) (forestAt (look (shape (a - 1)) s).2)) (total (shape (a - 1))) := by
  induction us generalizing z with
  | nil =>
    change z = z + fields 128 (fun _ => 0) _
    rw [fields_zero, Nat.add_zero]
  | cons u us ih =>
    have here := short u List.mem_cons_self
    have pos := first_pos h1
    have step : Table.innerCuts L (terms L a (u :: us)) z = Table.innerCuts L (terms L a us)
        (Table.products (long a u.2 >>> 128) (Table.spread L (long a u.1)) L.parts z) := rfl
    have content : ∀ s < total (shape (a - 1)), (if heads (shape (a - 1)) s = 0 then 0 else
        u.1 (forestAt (heads (shape (a - 1)) s))) < 2 ^ 64 := fun s hs => by
      have := heads_le (n := first a 0 - 1) (fun p hp => by have := (hL.bounds p hp).1; omega) hs
      split
      · exact Nat.two_pow_pos _
      · exact (here _ (size_forestAt.2 (by omega))).1
    rw [step, ih (fun v hv => short v (List.mem_cons_of_mem _ hv)),
      long_tail h1 (fun F hF => (here F hF).2.trans (by norm_num)), spread_eq hL hK h1 fun F hF => (here F hF).1,
      products_eq (u := fun k => u.2 (forestAt k)) (v := fun k => u.1 (forestAt k)) content
        (fun k hk => (here _ (size_forestAt.2 (by omega))).2) hL.parts
        (fun p hp => by have := (hL.bounds p hp).2; omega) (by omega) (fun s _ => by rw [Nat.zero_add]),
      Nat.mul_zero, pow_zero, Nat.one_mul, Nat.add_assoc, fields_add]
    rfl

/-! ## One number of trees -/

theorem level_eq (hL : LayoutSpec L K a) {t : ℕ} (hK : K < 100) (h1 : 1 ≤ a) (ha : a ≤ 10)
    (test : levelOK L K a t = true) {q : Domino.Forest → Domino.Forest → ℕ}
    (hq : ∀ I J, size I < a → size J < a → q I J < 2 ^ 128) :
    Table.moveHome (Table.route L.network (fields 128 (fun s =>
      q (forestAt (look (shape (a - 1)) s).1) (forestAt (look (shape (a - 1)) s).2)) (total (shape (a - 1)))))
        (level L t).blocks 0 =
      long a fun F => if t + 1 < trees F then q (front (t + 1) F) (rear (t + 1) F) else 0 := by
  simp only [levelOK, Bool.and_eq_true] at test
  obtain ⟨home, run, slots⟩ := test
  have run : tableIs a (2 ^ K) (slotNumber (shape (a - 1)) t)
    (Table.moveHome (Table.route L.network (counting K)) (level L t).blocks 0) = true := run
  have pos := first_pos h1
  have small : ∀ s, q (forestAt (look (shape (a - 1)) s).1) (forestAt (look (shape (a - 1)) s).2) < 2 ^ 128 := fun s => by
    have := look_le (n := first a 0 - 1) (fun p hp => by have := hL.bounds p hp; omega) s
    exact hq _ _ (size_forestAt.2 (by omega)) (size_forestAt.2 (by omega))
  have move : Moving (2 ^ K) fun x => Table.moveHome (Table.route L.network x) (level L t).blocks 0 :=
    hL.network.comp (s := fun x => Table.moveHome x (level L t).blocks 0) (home_moving (moving_zero _) home)
  rw [← fields_padded hL.total_le]
  refine (move.table hK ha hL.count_le run fun s _ => padded_lt (Nat.two_pow_pos _) (fun s _ => small s) s).trans
    (long_congr fun F hF => ?_)
  have slot := table_all ha slots hF
  unfold slotOK at slot
  by_cases h : t + 1 < trees F
  · have b : Nat.blt (Nat.succ t) (rowOf F).trees = true := by rw [Nat.blt_eq]; exact h
    have cut := rowOf_cut (F := F) h.le (0, 0, 0)
    rw [b, Bool.cond_true, show Nat.succ t = t + 1 from rfl, cut] at slot
    simp only [Bool.and_eq_true] at slot
    obtain ⟨⟨s1, s2⟩, e1, e2⟩ := slot
    have s1 : 0 < slotNumber (shape (a - 1)) t (rowOf F) := by rw [Nat.blt_eq] at s1; exact s1
    have s2 : slotNumber (shape (a - 1)) t (rowOf F) ≤ total (shape (a - 1)) := Nat.le_of_ble_eq_true s2
    have e1 : (look (shape (a - 1)) (slotNumber (shape (a - 1)) t (rowOf F) - 1)).1 = place (front (t + 1) F) :=
      Nat.eq_of_beq_eq_true e1
    have e2 : (look (shape (a - 1)) (slotNumber (shape (a - 1)) t (rowOf F) - 1)).2 = place (rear (t + 1) F) :=
      Nat.eq_of_beq_eq_true e2
    change (if slotNumber (shape (a - 1)) t (rowOf F) = 0 then 0 else _) = _
    rw [ite_eq_right s1.ne', ite_eq_left h, padded, ite_eq_left (by omega), e1, e2, forestAt_place, forestAt_place]
  · have b : Nat.blt (Nat.succ t) (rowOf F).trees = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]
      exact h
    have zero : slotNumber (shape (a - 1)) t (rowOf F) = 0 := by rw [slotNumber, b, Bool.cond_false]
    rw [ite_eq_left zero, ite_eq_right h]

/-- **The products of the cuts with t + 1 trees on the right**, both parts not empty, before the rounding. -/
theorem level_sum (hL : LayoutSpec L K a) {t : ℕ} (hK : K < 100) (h1 : 1 ≤ a) (ha : a ≤ 10)
    (test : levelOK L K a t = true) {us : List ((Domino.Forest → ℕ) × (Domino.Forest → ℕ))} (short : Short a us)
    (small : ∀ I J, size I < a → size J < a → pairSum us I J < 2 ^ 128) :
    Table.moveHome (Table.route L.network (Table.innerCuts L (terms L a us) 0)) (level L t).blocks 0 =
      long a fun F => if t + 1 < trees F then pairSum us (front (t + 1) F) (rear (t + 1) F) else 0 := by
  rw [innerCuts_eq hL hK h1 short, Nat.zero_add]
  exact level_eq hL hK h1 ha test small

/-- **The same with rounded products.** The network moves the products before they are rounded. -/
theorem level_round (hL : LayoutSpec L K a) {t : ℕ} (hK : K < 100) (h1 : 1 ≤ a) (ha : a ≤ 10)
    (test : levelOK L K a t = true) {us : List ((Domino.Forest → ℕ) × (Domino.Forest → ℕ))} (short : Short a us)
    (small : ∀ I J, size I < a → size J < a → pairSum us I J < 2 ^ 128) :
    Table.moveHome (Table.roundDown (Table.repeated (2 ^ K) (2 ^ 64 - 1)) 60
        (Table.route L.network (Table.innerCuts L (terms L a us) 0))) (level L t).blocks 0 =
      long a fun F => if t + 1 < trees F then pairSum us (front (t + 1) F) (rear (t + 1) F) / 2 ^ 60 % 2 ^ 64 else 0 := by
  have pos := first_pos h1
  have look_small : ∀ s, pairSum us (forestAt (look (shape (a - 1)) s).1) (forestAt (look (shape (a - 1)) s).2) <
      2 ^ 128 := fun s => by
    have := look_le (n := first a 0 - 1) (fun p hp => by have := hL.bounds p hp; omega) s
    exact small _ _ (size_forestAt.2 (by omega)) (size_forestAt.2 (by omega))
  obtain ⟨h, hh, plain, rounded⟩ := hL.network.round
    (f := padded (total (shape (a - 1))) fun s =>
      pairSum us (forestAt (look (shape (a - 1)) s).1) (forestAt (look (shape (a - 1)) s).2))
    (g := fun x => x / 2 ^ 60 % 2 ^ 64) (fun s _ => padded_lt (Nat.two_pow_pos _) (fun s _ => look_small s) s) rfl
    fun _ _ => (Nat.mod_lt _ (Nat.two_pow_pos 64)).trans (by norm_num)
  have same : fields 128 (fun s => padded (total (shape (a - 1))) (fun s =>
      pairSum us (forestAt (look (shape (a - 1)) s).1) (forestAt (look (shape (a - 1)) s).2)) s / 2 ^ 60 % 2 ^ 64)
        (2 ^ K) = fields 128 (fun s => pairSum us (forestAt (look (shape (a - 1)) s).1)
          (forestAt (look (shape (a - 1)) s).2) / 2 ^ 60 % 2 ^ 64) (total (shape (a - 1))) := by
    rw [← fields_padded hL.total_le]
    refine fields_congr fun s _ => ?_
    unfold padded
    split <;> rfl
  have round : Table.roundDown (Table.repeated (2 ^ K) (2 ^ 64 - 1)) 60 (fields 128 h (2 ^ K)) =
      fields 128 (fun s => h s / 2 ^ 60 % 2 ^ 64) (2 ^ K) := by
    change (fields 128 h (2 ^ K) >>> 60) &&& Table.repeated (2 ^ K) (2 ^ 64 - 1) = _
    rw [repeated_eq, fields_shift_and 60 hh fun _ _ => by norm_num]
    exact fields_congr fun s _ => by rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  rw [innerCuts_eq hL hK h1 short, Nat.zero_add, ← fields_padded hL.total_le, plain, round, ← rounded, same]
  exact level_eq hL hK h1 ha test (q := fun I J => pairSum us I J / 2 ^ 60 % 2 ^ 64) fun _ _ _ _ =>
    (Nat.mod_lt _ (Nat.two_pow_pos 64)).trans (by norm_num)

/-! ## All cuts -/

theorem front_zero (F : Domino.Forest) : front 0 F = F := by
  have h := join_front_rear 0 F
  have e : rear 0 F = .nil := trees_eq_zero.1 (by rw [trees_rear, Nat.zero_min])
  rwa [e, Domino.Forest.join_nil] at h

theorem rear_zero (F : Domino.Forest) : rear 0 F = .nil := trees_eq_zero.1 (by rw [trees_rear, Nat.zero_min])

/-- A sum over the cuts: the two cuts with an empty part, and the others by the number of trees on the right. -/
theorem sum_cuts_split {n : ℕ} (q : Domino.Forest → Domino.Forest → ℕ) {F : Domino.Forest} (hF : trees F ≤ n) :
    ((cuts F).map fun p => q p.1 p.2).sum = q .nil F + (if F = .nil then 0 else q F .nil) +
      ∑ t ∈ range n, if t + 1 < trees F then q (front (t + 1) F) (rear (t + 1) F) else 0 := by
  rw [sum_cuts]
  by_cases h : F = .nil
  · subst h
    rw [ite_eq_left rfl, sum_eq_zero fun t _ => ite_eq_right (by simp [trees])]
    simp [trees, front, rear]
  · obtain ⟨T, hT⟩ := Nat.exists_eq_succ_of_ne_zero fun e => h (trees_eq_zero.1 e)
    rw [ite_eq_right h, hT, Nat.succ_eq_add_one, sum_range_succ, sum_range_succ', front_zero, rear_zero, ← sum_filter,
      show (range n).filter (fun t => t + 1 < T + 1) = range T by ext t; simp only [mem_filter, mem_range]; omega,
      front_of_trees_le (by omega), rear_of_trees_le (by omega)]
    ring

theorem level_of_append {pre r : List Table.Level} {l : Table.Level} (h : L.levels = pre ++ l :: r) :
    level L r.length = l := by
  have n : L.levels.length - 1 - r.length = pre.length := by rw [h, List.length_append, List.length_cons]; omega
  change L.levels.getD (L.levels.length - 1 - r.length) _ = l
  rw [n, h, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

/-- What `moveHome` adds up over the levels. -/
theorem bringHome_eq {y : ℕ} {g : ℕ → Domino.Forest → ℕ}
    (each : ∀ t < L.levels.length, Table.moveHome y (level L t).blocks 0 = long a (g t)) {pre r : List Table.Level}
    (h : L.levels = pre ++ r) (v : ℕ) :
    Table.bringHome y r v = v + long a fun F => ∑ t ∈ range r.length, g t F := by
  induction r generalizing pre v with
  | nil =>
    change v = v + fields 128 (fun _ => 0) _
    rw [fields_zero, Nat.add_zero]
  | cons l r ih =>
    have lt : r.length < L.levels.length := by rw [h, List.length_append, List.length_cons]; omega
    have step : Table.bringHome y (l :: r) v = Table.bringHome y r (Table.moveHome y l.blocks v) := rfl
    have here := each _ lt
    rw [level_of_append h] at here
    rw [step, ih (pre := pre ++ [l]) (by rw [h, List.append_assoc]; rfl), moveHome_add, here, Nat.add_assoc, long_add]
    refine congrArg (v + ·) (long_congr fun F _ => ?_)
    rw [List.length_cons, sum_range_succ, Nat.add_comm]

theorem head_long (h1 : 1 ≤ a) {f : Domino.Forest → ℕ} (hf : ∀ F, size F < a → f F < 2 ^ 64) :
    Table.head (long a f) = f .nil := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (first_pos h1).ne'
  have zero := hf .nil h1
  change long a f &&& (2 ^ 64 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, long, hn, Nat.succ_eq_add_one, fields_cons, forestAt_zero,
    show 2 ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt zero]

theorem long_sub_head (h1 : 1 ≤ a) {f : Domino.Forest → ℕ} (hf : ∀ F, size F < a → f F < 2 ^ 64) :
    long a f - Table.head (long a f) = long a fun F => if F = .nil then 0 else f F := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (first_pos h1).ne'
  rw [head_long h1 hf, long, long, hn, Nat.succ_eq_add_one, fields_cons, fields_cons, forestAt_zero, ite_eq_left rfl,
    Nat.add_sub_cancel_left, Nat.zero_add]
  refine congrArg (2 ^ 128 * ·) (fields_congr fun k _ => (ite_eq_right fun e => ?_).symm)
  exact Nat.succ_ne_zero k (forestAt_injective (e.trans forestAt_zero.symm))

theorem outerCuts_eq (h1 : 1 ≤ a) {us : List ((Domino.Forest → ℕ) × (Domino.Forest → ℕ))} (short : Short a us) (x : ℕ) :
    Table.outerCuts (terms L a us) x =
      x + long a fun F => pairSum us .nil F + if F = .nil then 0 else pairSum us F .nil := by
  induction us generalizing x with
  | nil =>
    have e : long a (fun F => pairSum [] .nil F + if F = .nil then 0 else pairSum [] F .nil) = 0 := by
      refine (long_congr (g := fun _ => 0) fun F _ => ?_).trans (fields_zero 128 _)
      simp [pairSum]
    rw [e]
    rfl
  | cons u us ih =>
    have here := short u List.mem_cons_self
    have step : Table.outerCuts (terms L a (u :: us)) x = Table.outerCuts (terms L a us)
        (x + long a u.2 * Table.head (long a u.1) +
          (long a u.1 - Table.head (long a u.1)) * Table.head (long a u.2)) := rfl
    rw [step, ih fun v hv => short v (List.mem_cons_of_mem _ hv), long_sub_head h1 fun F hF => (here F hF).1,
      head_long h1 fun F hF => (here F hF).1, head_long h1 fun F hF => (here F hF).2, Nat.mul_comm _ (u.1 .nil),
      Nat.mul_comm _ (u.2 .nil), long_mul, long_mul, Nat.add_assoc, Nat.add_assoc, long_add, long_add]
    refine congrArg (x + ·) (long_congr fun F _ => ?_)
    by_cases h : F = .nil
    · simp only [h, ite_true, pairSum, List.map_cons, List.sum_cons]
      ring
    · simp only [h, ite_false, pairSum, List.map_cons, List.sum_cons]
      ring

/-- **For every forest F the field of `cutSum` is the sum over all cuts F = IJ, and over the terms, of V(I) · W(J).** -/
theorem cutSum_eq (hL : LayoutSpec L K a) (hK : K < 100) (h1 : 1 ≤ a) (ha : a ≤ 10)
    (test : ∀ t < a - 1, levelOK L K a t = true) {us : List ((Domino.Forest → ℕ) × (Domino.Forest → ℕ))}
    (short : Short a us) (small : ∀ I J, size I < a → size J < a → pairSum us I J < 2 ^ 128) :
    Table.cutSum L (terms L a us) = long a fun F => ((cuts F).map fun p => pairSum us p.1 p.2).sum := by
  change Table.bringHome (Table.route L.network (Table.innerCuts L (terms L a us) 0)) L.levels
    (Table.outerCuts (terms L a us) 0) = _
  rw [bringHome_eq (pre := []) (fun t ht => level_sum hL hK h1 ha (test t (hL.length ▸ ht)) short small) rfl,
    outerCuts_eq h1 short, Nat.zero_add, long_add]
  refine long_congr fun F hF => ?_
  have := trees_le_size F
  rw [sum_cuts_split (n := L.levels.length) (pairSum us) (by rw [hL.length]; omega)]

/-! ## A small case

The forests with at most two vertices stand in the fields 0 to 3, and only the forest with two trees, in the field 3, has
a cut with two nonempty parts. So there is one product, and it goes to the field 3. A move to the field 2 is refused. -/

/-- The layout for at most two vertices, with the distance d for the one product. -/
def smallLayout (d : ℕ) : Table.Layout where
  copies := [(128, 2 ^ 128 - 1, 0)]
  parts := [(2 ^ 64 - 1, 2 ^ 64 - 1)]
  network := []
  levels := [⟨[], 0, []⟩, ⟨[(2 ^ 128 - 1, true, d)], 0, []⟩]

example : layoutOK (smallLayout 384) 2 3 = true ∧ levelOK (smallLayout 384) 2 3 0 = true ∧
    levelOK (smallLayout 384) 2 3 1 = true ∧ levelOK (smallLayout 256) 2 3 0 = false := by decide +kernel

end Growth1324.Upper
