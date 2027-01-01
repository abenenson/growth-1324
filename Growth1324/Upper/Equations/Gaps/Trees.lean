module

public import Growth1324.Upper.Table.Gaps
public import Growth1324.Upper.Table.Shapes
public import Growth1324.Upper.LongNumbers.Operations
public import Growth1324.Upper.Equations.DescentErrors

@[expose] public section

/-! # The trees in the programs of the gaps

The functions of the gaps are trees that are read by the binary digits of the index. The site `2 n` has the place `n`.
This file says what the operations on such trees do at one place.

- `get_zip`: a tree is combined with another one place by place, if the first one is complete.
- `get_descend`: the walk through the rows and the shifted functions at the same time gives at the site `i` the sum
  `Columns.descend` over the end states of `i`.
- `bounds_spec`: the test of the nine trees says that they are the upper values `Columns.chance`. -/

open Finset

namespace Growth1324.Upper.Gaps

/-! ## One place of a tree -/

section trees
variable {α β γ : Type}

theorem get_node (l r : Table.Tree α) (n : ℕ) :
    (Table.Tree.node l r).get n = if n % 2 = 0 then l.get (n / 2) else r.get (n / 2) := by
  change cond (Nat.beq (n % 2) 0) (l.get (n / 2)) (r.get (n / 2)) = _
  obtain h | h := Nat.mod_two_eq_zero_or_one n <;> rw [h] <;> rfl

/-- No path in the tree is longer than `d`. -/
def shallow : ℕ → Table.Tree α → Prop
  | _, .leaf _ => True
  | 0, .node _ _ => False
  | d + 1, .node l r => shallow d l ∧ shallow d r

theorem shallow_leaf (d : ℕ) (x : α) : shallow d (.leaf x) := by cases d <;> trivial

theorem complete_node {d : ℕ} {l r : Table.Tree α} (h : (Table.Tree.node l r).complete (d + 1) = true) :
    l.complete d = true ∧ r.complete d = true := Bool.and_eq_true_iff.1 h

theorem shallow_of_complete {d : ℕ} {t : Table.Tree α} (h : t.complete d = true) : shallow d t := by
  induction d generalizing t with
  | zero => cases t with
    | leaf x => trivial
    | node l r => cases h
  | succ d ih => cases t with
    | leaf x => cases h
    | node l r => exact ⟨ih (complete_node h).1, ih (complete_node h).2⟩

theorem shallow_succ {d : ℕ} {t : Table.Tree α} (h : shallow d t) : shallow (d + 1) t := by
  induction d generalizing t with
  | zero => cases t with
    | leaf x => trivial
    | node l r => exact h.elim
  | succ d ih => cases t with
    | leaf x => trivial
    | node l r => exact ⟨ih h.1, ih h.2⟩

theorem get_shallow_zero {t : Table.Tree α} (h : shallow 0 t) (m : ℕ) : Table.Tree.leaf (t.get m) = t := by
  cases t with
  | leaf x => rfl
  | node l r => exact h.elim

/-- Only the last `d` digits of the index are read. -/
theorem get_mod {d : ℕ} {t : Table.Tree α} (h : shallow d t) (n : ℕ) : t.get n = t.get (n % 2 ^ d) := by
  induction d generalizing t n with
  | zero => cases t with
    | leaf x => rfl
    | node l r => exact h.elim
  | succ d ih => cases t with
    | leaf x => rfl
    | node l r =>
      rw [get_node, get_node, pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ← ih h.1, ← ih h.2]

theorem get_zip (f : α → β → γ) {d : ℕ} {a : Table.Tree α} {b : Table.Tree β} (ha : a.complete d = true)
    (hb : shallow d b) (n : ℕ) : (Table.Tree.zip f a b).get n = f (a.get n) (b.get n) := by
  induction d generalizing a b n with
  | zero => cases a with
    | leaf x => cases b with
      | leaf y => rfl
      | node l r => exact hb.elim
    | node l r => cases ha
  | succ d ih => cases a with
    | leaf x => cases ha
    | node l r =>
      obtain ⟨hl, hr⟩ := complete_node ha
      cases b with
      | leaf y =>
        rw [Table.Tree.zip, get_node, get_node, ih hl (shallow_leaf d y), ih hr (shallow_leaf d y)]
        split <;> rfl
      | node l' r' =>
        rw [Table.Tree.zip, get_node, get_node, get_node, ih hl hb.1, ih hr hb.2]
        split <;> rfl

theorem complete_zip (f : α → β → γ) {d : ℕ} {a : Table.Tree α} (ha : a.complete d = true) (b : Table.Tree β) :
    (Table.Tree.zip f a b).complete d = true := by
  induction d generalizing a b with
  | zero => cases a with
    | leaf x => rfl
    | node l r => cases ha
  | succ d ih => cases a with
    | leaf x => cases ha
    | node l r =>
      obtain ⟨hl, hr⟩ := complete_node ha
      cases b with
      | leaf y => exact Bool.and_eq_true_iff.2 ⟨ih hl _, ih hr _⟩
      | node l' r' => exact Bool.and_eq_true_iff.2 ⟨ih hl _, ih hr _⟩

theorem get_map (f : α → β) (t : Table.Tree α) (n : ℕ) : (t.map f).get n = f (t.get n) := by
  induction t generalizing n with
  | leaf x => rfl
  | node l r hl hr =>
    rw [Table.Tree.map, get_node, get_node, hl, hr]
    split <;> rfl

theorem complete_map (f : α → β) {d : ℕ} {t : Table.Tree α} (h : t.complete d = true) :
    (t.map f).complete d = true := by
  induction d generalizing t with
  | zero => cases t with
    | leaf x => rfl
    | node l r => cases h
  | succ d ih => cases t with
    | leaf x => cases h
    | node l r => exact Bool.and_eq_true_iff.2 ⟨ih (complete_node h).1, ih (complete_node h).2⟩

theorem get_build (d : ℕ) (f : ℕ → α) {n : ℕ} (h : n < 2 ^ d) : (Table.Tree.build d f).get n = f n := by
  induction d generalizing f n with
  | zero => rw [pow_zero, Nat.lt_one_iff] at h; rw [h]; rfl
  | succ d ih =>
    rw [pow_succ'] at h
    rw [Table.Tree.build, get_node, ih _ (by omega), ih _ (by omega)]
    change (if n % 2 = 0 then f (2 * (n / 2)) else f (2 * (n / 2) + 1)) = f n
    split <;> congr 1 <;> omega

theorem complete_build (d : ℕ) (f : ℕ → α) : (Table.Tree.build d f).complete d = true := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => exact Bool.and_eq_true_iff.2 ⟨ih _, ih _⟩

theorem get_of_all {p : α → Bool} {t : Table.Tree α} (h : t.all p = true) (n : ℕ) : p (t.get n) = true := by
  induction t generalizing n with
  | leaf x => exact h
  | node l r hl hr =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    rw [get_node]
    split
    exacts [hl a _, hr b _]

theorem get_left (t : Table.Tree α) (m : ℕ) : t.left.get m = t.get (2 * m) := by
  cases t with
  | leaf x => rfl
  | node l r =>
    rw [get_node, ite_eq_left (by omega), Nat.mul_div_cancel_left _ (by norm_num)]
    rfl

theorem get_right (t : Table.Tree α) (m : ℕ) : t.right.get m = t.get (2 * m + 1) := by
  cases t with
  | leaf x => rfl
  | node l r =>
    rw [get_node, ite_eq_right (by omega), show (2 * m + 1) / 2 = m by omega]
    rfl

theorem shallow_children {d : ℕ} {t : Table.Tree α} (h : shallow (d + 1) t) :
    shallow d t.left ∧ shallow d t.right := by
  cases t with
  | leaf x => exact ⟨shallow_leaf d x, shallow_leaf d x⟩
  | node l r => exact h

theorem shallow_left {d : ℕ} {t : Table.Tree α} (h : shallow d t) : shallow d t.left := by
  cases d with
  | zero => cases t with
    | leaf x => trivial
    | node l r => exact h.elim
  | succ d => exact shallow_succ (shallow_children h).1

end trees

/-! ## The lowest digit 1 -/

theorem closed_even (m : ℕ) : Table.closed (2 * m) = 2 * Table.closed m := by
  change 2 * m &&& (2 * m - 1) = 2 * (m &&& (m - 1))
  obtain rfl | h := Nat.eq_zero_or_pos m
  · rfl
  · have e := and_cons (w := 1) (2 * m) (m := 1) (by norm_num) (m - 1)
    rw [pow_one, show 1 + 2 * (m - 1) = 2 * m - 1 by omega, Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ (by norm_num), Nat.zero_and, Nat.zero_add] at e
    exact e

theorem closed_odd (m : ℕ) : Table.closed (2 * m + 1) = 2 * m := by
  change (2 * m + 1) &&& (2 * m + 1 - 1) = 2 * m
  have e := and_cons (w := 1) (2 * m + 1) (m := 0) (by norm_num) m
  rw [pow_one, Nat.zero_add, Nat.and_zero, Nat.zero_add, show (2 * m + 1) / 2 = m by omega, Nat.and_self] at e
  exact e

/-- The site with the place `m`. -/
def site (m : ℕ) : Mask := ⟨2 * m % 512, Nat.mod_lt _ (by norm_num)⟩

theorem site_site (m : ℕ) : Site (site m) := by
  change 2 * m % 512 % 2 = 0
  omega

theorem site_half {i : Mask} (h : Site i) : site (i.val / 2) = i := by
  have := i.isLt
  have h : i.val % 2 = 0 := h
  apply Fin.ext
  change 2 * (i.val / 2) % 512 = i.val
  omega

theorem site_val {m : ℕ} (h : m < 256) : (site m).val = 2 * m := Nat.mod_eq_of_lt (by omega)

/-! ## The walk through the rows -/

theorem get_sumRows (f : ℕ → ℕ) {d : ℕ} {rows : Table.Tree (List ℕ)} (found : Bool) {ts : List (Table.Tree ℕ)} {n : ℕ}
    (hr : rows.complete d = true) (ht : ∀ t ∈ ts, shallow d t) (hn : n < 2 ^ d) :
    (Table.sumRows f rows found ts).get n = f (Table.rowSum
      (ts.map fun t => .leaf (t.get (cond found n (Table.closed n)))) (rows.get n) 0) := by
  induction d generalizing rows found ts n with
  | zero => cases rows with
    | node l r => cases hr
    | leaf ws =>
      have e : ts.map (fun t => Table.Tree.leaf (t.get (cond found n (Table.closed n)))) = ts :=
        (List.map_congr_left fun t h => get_shallow_zero (ht t h) _).trans (List.map_id _)
      rw [e]
      rfl
  | succ d ih => cases rows with
    | leaf ws => cases hr
    | node l r =>
      obtain ⟨hl, hr⟩ := complete_node hr
      rw [pow_succ'] at hn
      have left : ∀ t ∈ ts.map Table.Tree.left, shallow d t := by
        intro t h
        obtain ⟨t', h', rfl⟩ := List.mem_map.1 h
        exact (shallow_children (ht t' h')).1
      have right : ∀ t ∈ ts.map Table.Tree.right, shallow d t := by
        intro t h
        obtain ⟨t', h', rfl⟩ := List.mem_map.1 h
        exact (shallow_children (ht t' h')).2
      rw [Table.sumRows, get_node, get_node]
      obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.mul_div_cancel_left _ (by norm_num),
          ih found hl left (by omega), List.map_map]
        congr 3
        funext t
        cases found
        · simp only [Function.comp_apply, Bool.cond_false, get_left, closed_even]
        · simp only [Function.comp_apply, Bool.cond_true, get_left]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), show (2 * m + 1) / 2 = m by omega]
        cases found
        · rw [Bool.cond_false, ih true hr left (by omega), List.map_map]
          simp only [Function.comp_def, Bool.cond_true, Bool.cond_false, get_left, closed_odd]
        · rw [Bool.cond_true, ih true hr right (by omega), List.map_map]
          simp only [Function.comp_def, Bool.cond_true, get_right]

theorem map_shifts {β : Type} (h : ℕ → β) (u : Table.Tree ℕ) (m k a : ℕ) (v : Table.Tree ℕ)
    (e : ∀ x, v.get x = u.get (2 ^ a * x)) : (Table.shifts k v).map (fun t => h (t.get m)) =
      (List.range' a k).map fun g => h (u.get (2 ^ g * m)) := by
  induction k generalizing a v with
  | zero => rfl
  | succ k ih =>
    rw [Table.shifts, List.map_cons, List.range'_succ, List.map_cons, e, ih (a + 1) v.left fun x => by
      rw [get_left, e, pow_succ, mul_assoc]]

theorem shallow_shifts {d : ℕ} (k : ℕ) {v : Table.Tree ℕ} (h : shallow d v) :
    ∀ t ∈ Table.shifts k v, shallow d t := by
  induction k generalizing v with
  | zero => intro t ht; cases ht
  | succ k ih =>
    intro t ht
    obtain rfl | ht := List.mem_cons.1 ht
    exacts [h, ih (shallow_left h) t ht]

/-- Once the end state is 0, it stays 0. -/
theorem fallen_zero {i a g : ℕ} (h : a ≤ g) (e : Table.fallen i a = 0) : Table.fallen i g = 0 := by
  have e : Table.closed i <<< a % 512 = 0 := e
  change Table.closed i <<< g % 512 = 0
  rw [Nat.shiftLeft_eq] at e ⊢
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, ← mul_assoc, Nat.mul_mod, e, Nat.zero_mul, Nat.zero_mod]

/-- The row stops at the first end state 0, and nothing is lost. -/
theorem rowSum_weights (C : ℕ → ℕ → ℕ) (i : ℕ) (z : ℕ → ℕ) (k a x : ℕ) :
    Table.rowSum ((List.range' a k).map fun g => .leaf (z g)) (Table.weights C i (List.range' a k)) x =
      x + ∑ g ∈ Ico a (a + k), if Table.fallen i g = 0 then 0 else z g * Table.head (C i g) := by
  induction k generalizing a x with
  | zero => simp [Table.rowSum]
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, Table.weights]
    by_cases h : Table.fallen i a = 0
    · rw [h]
      have none : ∑ g ∈ Ico a (a + (k + 1)), (if Table.fallen i g = 0 then 0 else z g * Table.head (C i g)) = 0 :=
        sum_eq_zero fun g hg => ite_eq_left (fallen_zero (mem_Ico.1 hg).1 h)
      rw [none]
      rfl
    · have b : Nat.beq (Table.fallen i a) 0 = false := by
        rw [Bool.eq_false_iff]
        exact fun e => h (Nat.eq_of_beq_eq_true e)
      rw [b, Bool.cond_false]
      change Table.rowSum _ _ (x + z a * Table.head (C i a)) = _
      rw [ih, sum_eq_sum_Ico_succ_bot (by omega : a < a + (k + 1)), ite_eq_right h,
        show a + 1 + k = a + (k + 1) by omega, add_assoc]

/-! ## One first descent -/

variable {K : Columns}

/-- The tree of the rows for the empty forest. -/
structure RowsOf (K : Columns) (rows : Table.Tree (List ℕ)) : Prop where
  complete : rows.complete 8 = true
  row : ∃ (C : ℕ → ℕ → ℕ) (c : ℕ → ℕ), (∀ n < 256, rows.get n = Table.weightRow C c (2 * n)) ∧
    (∀ i : Mask, Table.head (c i) = K.c .nil i) ∧ ∀ (i : Mask) (g : ℕ), g < 8 → Table.head (C i g) = K.C g .nil i

/-- One first descent of a function `w`, whose values at the sites stand in the tree `v`. -/
theorem get_descend (f : ℕ → ℕ) {rows : Table.Tree (List ℕ)} (h : RowsOf K rows) {v : Table.Tree ℕ} (hv : shallow 8 v)
    {w : Mask → ℕ} (hw : ∀ m < 256, v.get m = w (site m)) {n : ℕ} (hn : n < 256) :
    (Table.descend f rows v).get n = f (K.descend .nil w (site n)) := by
  obtain ⟨C, c, row, zero, ends⟩ := h.row
  have even := site_val hn
  have low : (down (site n)).val = 2 * Table.closed n := by
    rw [← closed_even, ← even]
    rfl
  have value : ∀ g, v.get (2 ^ g * Table.closed n) = w (fall g (site n)) := by
    intro g
    rw [get_mod hv, show 2 ^ 8 = 256 from rfl, hw _ (Nat.mod_lt _ (by norm_num))]
    congr 1
    apply Fin.ext
    change 2 * (2 ^ g * Table.closed n % 256) % 512 = 2 ^ g * (down (site n)).val % 512
    rw [low, show 2 ^ g * (2 * Table.closed n) = 2 * (2 ^ g * Table.closed n) by ring]
    omega
  have zeros : ∀ g, Table.fallen (2 * n) g = 0 ↔ fall g (site n) = 0 := by
    intro g
    have e : Table.fallen (2 * n) g = (fall g (site n)).val := by
      change Table.closed (2 * n) <<< g % 512 = 2 ^ g * (down (site n)).val % 512
      rw [low, closed_even, Nat.shiftLeft_eq, Nat.mul_comm]
    rw [e]
    exact ⟨fun e => Fin.ext e, fun e => by rw [e]; rfl⟩
  have first : v.get 0 = w 0 := hw 0 (by norm_num)
  have list : Table.eight = List.range' 0 8 := rfl
  have start : ∀ t ∈ (Table.Tree.leaf (v.get 0) :: Table.shifts 8 v), shallow 8 t := by
    intro t ht
    obtain rfl | ht := List.mem_cons.1 ht
    exacts [shallow_leaf 8 _, shallow_shifts 8 hv t ht]
  rw [Table.descend, get_sumRows f false h.complete start hn, List.map_cons, Bool.cond_false,
    map_shifts Table.Tree.leaf v (Table.closed n) 8 0 v fun x => by rw [pow_zero, one_mul],
    row n hn, Table.weightRow, list]
  congr 1
  change Table.rowSum _ _ (0 + v.get 0 * Table.head (c (2 * n))) = _
  rw [rowSum_weights C (2 * n) (fun g => v.get (2 ^ g * Table.closed n)), Nat.zero_add, Nat.zero_add, Columns.descend,
    nearNat, Nat.add_comm, ← range_eq_Ico]
  congr 1
  · refine sum_congr rfl fun g hg => ?_
    have head := ends (site n) g (mem_range.1 hg)
    rw [even] at head
    simp only [zeros, value, head, Nat.mul_comm (w _)]
  · have head := zero (site n)
    rw [even] at head
    rw [first, head, Nat.mul_comm]

theorem complete_sumRows (f : ℕ → ℕ) {d : ℕ} {rows : Table.Tree (List ℕ)} (hr : rows.complete d = true) (found : Bool)
    (ts : List (Table.Tree ℕ)) : (Table.sumRows f rows found ts).complete d = true := by
  induction d generalizing rows found ts with
  | zero => cases rows with
    | leaf x => rfl
    | node l r => cases hr
  | succ d ih => cases rows with
    | leaf x => cases hr
    | node l r => exact Bool.and_eq_true_iff.2 ⟨ih (complete_node hr).1 _ _, ih (complete_node hr).2 _ _⟩

/-! ## The nine trees of upper values -/

/-- The trees are complete and hold the values `chance (j + 1)`, `chance (j + 2)`, … at the sites. -/
def ChancesFrom (K : Columns) : ℕ → List (Table.Tree ℕ) → Prop
  | _, [] => True
  | j, t :: r => t.complete 8 = true ∧ (∀ m < 256, t.get m = K.chance (j + 1) (site m)) ∧ ChancesFrom K (j + 1) r

theorem bounds_spec {rows : Table.Tree (List ℕ)} (h : RowsOf K rows) {l : List (Table.Tree ℕ)} (j : ℕ)
    {v : Table.Tree ℕ} (hl : (l.all fun t => t.complete 8) = true) (hv : v.complete 8 = true)
    (values : ∀ m < 256, v.get m = K.chance j (site m)) (ok : Table.boundsOK rows l v = true) :
    ChancesFrom K j l := by
  induction l generalizing j v with
  | nil => trivial
  | cons t r ih =>
    obtain ⟨ht, hr⟩ := Bool.and_eq_true_iff.1 hl
    obtain ⟨same, rest⟩ := Bool.and_eq_true_iff.1 ok
    have here : ∀ m < 256, t.get m = K.chance (j + 1) (site m) := by
      intro m hm
      have full : (Table.descendUp rows v).complete 8 = true := complete_sumRows _ h.complete _ _
      have e : (Table.Tree.zip Nat.beq t (Table.descendUp rows v)).get m = true := get_of_all same m
      rw [get_zip Nat.beq ht (shallow_of_complete full)] at e
      rw [Nat.eq_of_beq_eq_true e, Table.descendUp, get_descend _ h (shallow_of_complete hv) values hm, Columns.chance]
      change (_ >>> 60) + 1 = _
      rw [Nat.shiftRight_eq_div_pow]
    exact ⟨ht, here, ih (j + 1) hr ht here rest⟩

end Growth1324.Upper.Gaps
