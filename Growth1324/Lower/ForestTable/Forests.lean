module

public import Growth1324.Lower.ForestTable.Ranges
public import Growth1324.Lower.ProductRows.Entries
public import Growth1324.Lower.MaskedJoins.Forest

@[expose] public section

/-!
# Forests by number

The forests with at most seven vertices have the numbers 0 to 625, in the order of their sizes. `forest s i` is the
forest with the number i, read from the tables, and `code s` gives the number of a forest. If the tables pass
`Catalog`, the two are inverse to each other, and the operations on numbers are the operations on forests.
-/

namespace Growth1324.Lower.ForestTable
open TreeGaps ProductRows ProductRows.Table
open MaskedJoins (node children promote children_node node_children half_node)

theorem pick_eq (b : Bool) (x y : ℕ) : pick b x y = if b then x else y := by cases b <;> rfl

theorem field_past {w x n i : ℕ} (h : Nat.beq (Nat.shiftRight x (w * n)) 0 = true) (le : n ≤ i) : field w x i = 0 := by
  have h : x >>> (w * n) = 0 := Nat.eq_of_beq_eq_true h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [field_eq, Nat.mul_add, Nat.shiftRight_add, h, Nat.zero_shiftRight, Nat.zero_mod]

theorem page_ok {w n x i : ℕ} {f : ℕ → Bool} (h : pageTest w n x f = true) (ne : field w x i ≠ 0) :
    i < n ∧ f i = true := by
  rw [pageTest, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  have lt : i < span w x := by
    by_contra no
    exact ne (field_past h.2.1 (le_of_not_gt no))
  exact ⟨lt.trans_le h.1, below_iff.mp h.2.2 i lt⟩

theorem field_lt (w x i : ℕ) : field w x i < 2 ^ w := by
  rw [field_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos w)

theorem mass_le (i : ℕ) : mass i ≤ 7 := by
  unfold mass
  split_ifs <;> decide

theorem small_iff (i : ℕ) : mass i < 7 ↔ i < 197 := by
  unfold mass
  split_ifs <;> omega

theorem fewer_iff (i n : ℕ) (h : n ≤ 7) : i < fewer (n + 1) ↔ i < 626 ∧ mass i ≤ n := by
  have table : (n = 0 ∧ fewer (n + 1) = 1) ∨ (n = 1 ∧ fewer (n + 1) = 2) ∨
      (n = 2 ∧ fewer (n + 1) = 4) ∨ (n = 3 ∧ fewer (n + 1) = 9) ∨
      (n = 4 ∧ fewer (n + 1) = 23) ∨ (n = 5 ∧ fewer (n + 1) = 65) ∨
      (n = 6 ∧ fewer (n + 1) = 197) ∨ (n = 7 ∧ fewer (n + 1) = 626) := by
    have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold mass
  split_ifs <;> omega

theorem size_take (F : Forest) (i : ℕ) : size (F.take i) ≤ size F := by
  have := size_append (F.take i) (F.drop i)
  rw [List.take_append_drop] at this
  omega

theorem size_drop (F : Forest) (i : ℕ) : size (F.drop i) ≤ size F := by
  have := size_append (F.take i) (F.drop i)
  rw [List.take_append_drop] at this
  omega

namespace Store
variable (s : Store)

/-- The tables of the forests pass their tests. -/
structure Catalog : Prop where
  split : ∀ i, 0 < i → i < 626 → s.splitTest i = true
  cons : ∀ d < 197, s.consTest d = true
  shape : ∀ i < 626, s.shapeTest i = true
  past : Nat.beq (Nat.shiftRight s.bounds (10 * 626)) 0 = true

def decode : ℕ → ℕ → Forest
  | 0, _ => []
  | n + 1, i => if i = 0 then [] else node (decode n (s.hd i)) :: decode n (s.tl i)

/-- The forest with the number i. -/
def forest (i : ℕ) : Forest := s.decode 7 i

noncomputable def encode : ℕ → Forest → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, a :: H => s.pair (encode n (children a)) (encode n H)

/-- The number of a forest. A forest with more than seven vertices gets the number 1023, which no table uses. -/
noncomputable def code (F : Forest) : ℕ := if size F ≤ 7 then s.encode 7 F else 1023

theorem decode_zero (n : ℕ) : s.decode n 0 = [] := by cases n <;> simp [decode]
theorem encode_nil (n : ℕ) : s.encode n [] = 0 := by cases n <;> rfl

theorem forest_zero : s.forest 0 = [] := s.decode_zero 7

theorem code_nil : s.code [] = 0 := by
  rw [code, ite_eq_left (show size [] ≤ 7 from Nat.zero_le 7), encode_nil]

theorem roots_succ (n i : ℕ) : s.roots (n + 1) i = if i = 0 then [] else s.hd i :: s.roots n (s.tl i) := by
  cases i <;> rfl

namespace Catalog
variable {s} (v : s.Catalog) {i d t n m : ℕ}
include v

theorem parts (h : 0 < i) (k : i < 626) :
    s.hd i < 197 ∧ s.tl i < i ∧ mass (s.hd i) + 1 + mass (s.tl i) = mass i ∧ s.pair (s.hd i) (s.tl i) = i :=
  of_decide_eq_true (v.split i h k)

theorem paired (ht : t < 626) (bd : mass d + 1 + mass t ≤ 7) :
    0 < s.pair d t ∧ s.pair d t < 626 ∧ s.hd (s.pair d t) = d ∧ s.tl (s.pair d t) = t ∧
      mass (s.pair d t) = mass d + 1 + mass t := by
  have q := v.cons d ((small_iff d).mp (by omega))
  have lt : t < fewer (7 - mass d) := by
    rw [show 7 - mass d = 6 - mass d + 1 by omega, fewer_iff t _ (by omega)]
    omega
  simp only [consTest, List.all_eq_true, List.mem_range, decide_eq_true_eq] at q
  obtain ⟨pos, sz, x, y⟩ := q t lt
  have e := (v.parts pos sz).2.2.1
  rw [x, y] at e
  exact ⟨pos, sz, x, y, e.symm⟩

theorem decode_ok (n m : ℕ) (hi : i < 626) (b : mass i ≤ n) (c : mass i ≤ m) :
    size (s.decode n i) = mass i ∧ s.encode m (s.decode n i) = i ∧ s.decode n i = s.decode m i := by
  induction n generalizing m i with
  | zero =>
    by_cases e : i = 0
    · subst i; rw [decode_zero, encode_nil, decode_zero]; exact ⟨rfl, rfl, rfl⟩
    · unfold mass at b; split_ifs at b <;> omega
  | succ n ih =>
    by_cases e : i = 0
    · subst i; rw [decode_zero, encode_nil, decode_zero]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨a, t', sz, rep⟩ := v.parts (by omega : 0 < i) hi
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨da, ea, fa⟩ := ih (i := s.hd i) m (by omega) (by omega) (by omega)
      obtain ⟨dt, et, ft⟩ := ih (i := s.tl i) m (by omega) (by omega) (by omega)
      have step (k : ℕ) : s.decode (k + 1) i = node (s.decode k (s.hd i)) :: s.decode k (s.tl i) := by
        rw [decode, ite_eq_right e]
      rw [step n, step m, size_cons, half_node, da, dt, sz, encode, children_node, ea, et, rep, fa, ft]
      exact ⟨rfl, rfl, rfl⟩

theorem encode_ok (n : ℕ) (D : Forest) (h : size D ≤ n) (k : size D ≤ 7) :
    s.encode n D < 626 ∧ mass (s.encode n D) = size D ∧ s.decode n (s.encode n D) = D := by
  induction n generalizing D with
  | zero =>
    cases D with
    | nil => rw [encode_nil, decode_zero]; exact ⟨by decide, rfl, rfl⟩
    | cons a H => rw [size_cons] at h; have := (tree_counts a).2.2; omega
  | succ n ih =>
    cases D with
    | nil => rw [encode_nil, decode_zero]; exact ⟨by decide, rfl, rfl⟩
    | cons a H =>
      rw [← node_children a, size_cons, half_node] at h k
      obtain ⟨_, sa, ea⟩ := ih (children a) (by omega) (by omega)
      obtain ⟨bt, st, et⟩ := ih H (by omega) (by omega)
      obtain ⟨pos, lt, x, y, z⟩ := v.paired (d := s.encode n (children a)) bt (by omega)
      rw [encode, decode, ite_eq_right (Nat.ne_of_gt pos), x, y, ea, et, node_children]
      refine ⟨lt, ?_, rfl⟩
      rw [z, sa, st, size_cons, ← half_node, node_children]

/-- The forest with the number i has `mass i` vertices, and its number is i. -/
theorem read (hi : i < 626) : size (s.forest i) = mass i ∧ s.code (s.forest i) = i := by
  have h := v.decode_ok 7 7 hi (mass_le _) (mass_le _)
  refine ⟨h.1, ?_⟩
  rw [code, ite_eq_left (by rw [forest, h.1]; exact mass_le i)]
  exact h.2.1

theorem write (D : Forest) (h : size D ≤ 7) :
    s.code D < 626 ∧ mass (s.code D) = size D ∧ s.forest (s.code D) = D := by
  rw [code, ite_eq_left h]
  exact v.encode_ok 7 D h h

/-- The number of a forest, from its forest. -/
theorem code_eq (hi : i < 626) {D : Forest} (e : s.forest i = D) : s.code D = i := e ▸ (v.read hi).2

theorem of_code {D : Forest} (lt : s.code D < 626) : size D ≤ 7 ∧ s.forest (s.code D) = D := by
  by_cases h : size D ≤ 7
  · exact ⟨h, (v.write D h).2.2⟩
  · rw [code, ite_eq_right h] at lt
    omega

theorem empty (hi : i < 626) : s.forest i = [] ↔ i = 0 := by
  constructor
  · intro e
    rw [← (v.read hi).2, e, code_nil]
  · rintro rfl
    exact s.forest_zero

theorem view (hi : 0 < i) (bi : i < 626) : s.forest i = node (s.forest (s.hd i)) :: s.forest (s.tl i) := by
  obtain ⟨a, b, e, _⟩ := v.parts hi bi
  have bd := mass_le i
  have da := (v.decode_ok 6 7 (by omega : s.hd i < 626) (by omega) (mass_le _)).2.2
  have db := (v.decode_ok 6 7 (by omega : s.tl i < 626) (by omega) (mass_le _)).2.2
  change s.decode (6 + 1) i = _
  rw [decode, ite_eq_right hi.ne', da, db]
  rfl

theorem roots_ok (n : ℕ) (hi : i < 626) (b : mass i ≤ n) :
    (s.roots n i).map (fun a => node (s.forest a)) = s.forest i ∧ ∀ a ∈ s.roots n i, a < 197 := by
  induction n generalizing i with
  | zero =>
    have z : i = 0 := by unfold mass at b; split_ifs at b <;> omega
    subst i
    rw [forest_zero]
    exact ⟨rfl, fun a m => (List.not_mem_nil m).elim⟩
  | succ n ih =>
    rw [roots_succ]
    by_cases z : i = 0
    · subst i
      rw [forest_zero]
      exact ⟨rfl, fun a m => (List.not_mem_nil m).elim⟩
    obtain ⟨a, b', sz, _⟩ := v.parts (by omega) hi
    obtain ⟨e, l⟩ := ih (i := s.tl i) (by omega) (by omega)
    rw [ite_eq_right z, v.view (by omega) hi, List.map_cons, e]
    exact ⟨rfl, List.forall_mem_cons.mpr ⟨a, l⟩⟩

theorem join_ok (l : List ℕ) (small : ∀ a ∈ l, a < 197) (h : size (l.map fun a => node (s.forest a)) ≤ 7) :
    s.join l < 626 ∧ s.forest (s.join l) = l.map fun a => node (s.forest a) := by
  induction l with
  | nil => exact ⟨show 0 < 626 by decide, s.forest_zero⟩
  | cons a l ih =>
    obtain ⟨sa, sl⟩ := List.forall_mem_cons.mp small
    rw [List.map_cons, size_cons, half_node, (v.read (by omega : a < 626)).1] at h
    obtain ⟨lt, e⟩ := ih sl (by omega)
    have m := (v.read lt).1
    rw [e] at m
    obtain ⟨pos, bd, x, y, _⟩ := v.paired (d := a) lt (by omega)
    change s.pair a (s.join l) < 626 ∧ s.forest (s.pair a (s.join l)) = _
    rw [v.view pos bd, x, y, e]
    exact ⟨bd, rfl⟩

/-- A list that is made of the trees of forests gives their number, if it has at most seven vertices. -/
theorem join_eq {l : List ℕ} {D : Forest} (small : ∀ a ∈ l, a < 197) (e : l.map (fun a => node (s.forest a)) = D)
    (h : size D ≤ 7) : s.join l < 626 ∧ s.forest (s.join l) = D ∧ s.code D = s.join l := by
  subst e
  obtain ⟨a, b⟩ := v.join_ok l small h
  exact ⟨a, b, v.code_eq a b⟩

variable {a h : ℕ}

theorem len_eq (hi : i < 626) : s.len i = (s.forest i).length := by
  have t := v.shape i hi
  simp only [shapeTest, Bool.and_eq_true, Nat.beq_eq] at t
  rw [t.1, ← (v.roots_ok 7 hi (mass_le i)).1, List.length_map]

/-- A nonzero entry of `flats` is the number of trees of a forest of single vertices. -/
theorem flat (hi : i < 626) (ne : field 3 s.flats i ≠ 0) :
    s.forest i = List.replicate (field 3 s.flats i) (node []) := by
  have t := v.shape i hi
  simp only [shapeTest, Bool.and_eq_true] at t
  have u := t.2.1
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero ne
  rw [e] at u
  simp only [Bool.and_eq_true, every_iff, Nat.beq_eq] at u
  have r := (v.roots_ok 7 hi (mass_le i)).1
  rw [e, u.2, v.len_eq hi]
  refine List.eq_replicate_iff.mpr ⟨rfl, fun x m => ?_⟩
  rw [← r] at m
  obtain ⟨a, ma, rfl⟩ := List.mem_map.mp m
  rw [← u.1 a ma, forest_zero]

/-- A place below 2055 belongs to two forests with at most seven vertices together. -/
theorem bounded (lt : h < field 10 s.bounds a) : a < 626 ∧ h < 626 ∧ mass a + mass h ≤ 7 := by
  have ha : a < 626 := by
    by_contra no
    rw [field_past v.past (le_of_not_gt no)] at lt
    omega
  have t := v.shape a ha
  simp only [shapeTest, Bool.and_eq_true, Nat.beq_eq] at t
  rw [t.2.2, show 8 - mass a = 7 - mass a + 1 by have := mass_le a; omega, fewer_iff h _ (by omega)] at lt
  have := mass_le a
  omega

theorem size_pair (ha : a < 626) (hh : h < 626) (le : mass a + mass h ≤ 7) :
    size (s.forest a ++ s.forest h) ≤ 7 := by
  rwa [size_append, (v.read ha).1, (v.read hh).1]

theorem front_ok (ha : a < 626) (hh : h < 626) (le : mass a + mass h ≤ 7) (i : ℕ) :
    s.front a h i < 626 ∧ s.forest (s.front a h i) = (s.forest a ++ s.forest h).take i := by
  obtain ⟨ea, la⟩ := v.roots_ok 7 ha (mass_le a)
  obtain ⟨eh, lh⟩ := v.roots_ok 7 hh (mass_le h)
  have r := v.join_eq (l := (s.roots 7 a ++ s.roots 7 h).take i) (D := (s.forest a ++ s.forest h).take i)
    (fun x m => (List.mem_append.mp (List.mem_of_mem_take m)).elim (la x) (lh x))
    (by rw [List.map_take, List.map_append, ea, eh]) ((size_take _ _).trans (v.size_pair ha hh le))
  exact ⟨r.1, r.2.1⟩

theorem active_ok (ha : a < 626) (i : ℕ) : s.active a i < 626 ∧ s.code ((s.forest a).drop i) = s.active a i := by
  obtain ⟨ea, la⟩ := v.roots_ok 7 ha (mass_le a)
  have r := v.join_eq (l := (s.roots 7 a).drop i) (D := (s.forest a).drop i)
    (fun x m => la x (List.mem_of_mem_drop m)) (by rw [List.map_drop, ea])
    ((size_drop _ _).trans ((v.read ha).1.trans_le (mass_le a)))
  exact ⟨r.1, r.2.2⟩

theorem waiting_ok (ha : a < 626) (hh : h < 626) (i : ℕ) :
    s.waiting a h i < 626 ∧ s.code ((s.forest h).drop (i - (s.forest a).length)) = s.waiting a h i := by
  obtain ⟨eh, lh⟩ := v.roots_ok 7 hh (mass_le h)
  have r := v.join_eq (l := (s.roots 7 h).drop (i - s.len a)) (D := (s.forest h).drop (i - s.len a))
    (fun x m => lh x (List.mem_of_mem_drop m)) (by rw [List.map_drop, eh])
    ((size_drop _ _).trans ((v.read hh).1.trans_le (mass_le h)))
  rw [← v.len_eq ha]
  exact ⟨r.1, r.2.2⟩

theorem promoted_ok (pos : 0 < a) (ha : a < 626) :
    s.promoted a < 626 ∧ s.code (promote (s.forest a)) = s.promoted a := by
  obtain ⟨x, y, sz, _⟩ := v.parts pos ha
  have bd := mass_le a
  obtain ⟨ea, la⟩ := v.roots_ok 7 (by omega : s.hd a < 626) (mass_le _)
  obtain ⟨eh, lh⟩ := v.roots_ok 7 (by omega : s.tl a < 626) (mass_le _)
  rw [v.view pos ha, MaskedJoins.promote_node]
  have r := v.join_eq (l := s.roots 7 (s.hd a) ++ s.roots 7 (s.tl a)) (D := s.forest (s.hd a) ++ s.forest (s.tl a))
    (fun x m => (List.mem_append.mp m).elim (la x) (lh x)) (by rw [List.map_append, ea, eh])
    (v.size_pair (by omega) (by omega) (by omega))
  exact ⟨r.1, r.2.2⟩

end Catalog
end Store
end Growth1324.Lower.ForestTable
