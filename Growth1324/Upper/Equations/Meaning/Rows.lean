module

public import Growth1324.Upper.Order.LastVertex
public import Growth1324.Upper.LongNumbers.Operations

/-! # A table of the forests in numbers

A `Row` holds the numbers of one forest F: its place, its size, how many trees it has, the place of F without its first
root, the place of F without its last vertex, and the places of the two parts of every cut. The rows of the forests
with one more vertex follow from the rows before by `Row.root`, so the kernel can compute all 6918 of them. `rowOf` is
the row of a forest by its meaning, and `map_rowOf` says that the computed table is the right one.

`pack` writes a list of numbers as one long number, and `fields_table` says that a long number computed from the table
has the expected field for every forest. -/

@[expose] public section
open Domino Finset

namespace Growth1324.Upper

/-! ## Numbers that the kernel computes -/

/-- The table of `first_values`. -/
def firsts : List (List ℕ) :=
  [[0, 1], [1, 1, 2], [2, 2, 3, 4], [4, 4, 6, 8, 9], [9, 9, 14, 19, 22, 23], [23, 23, 37, 51, 60, 64, 65],
    [65, 65, 107, 149, 177, 191, 196, 197], [197, 197, 329, 461, 551, 599, 619, 625, 626],
    [626, 626, 1055, 1484, 1781, 1946, 2021, 2048, 2055, 2056],
    [2056, 2056, 3486, 4916, 5917, 6489, 6764, 6874, 6909, 6917, 6918]]

/-- `first a t` for at most nine vertices. -/
def start (a t : ℕ) : ℕ := (firsts.getD a []).getD t 0

/-- The place of `root t F`, if F has the place p and the size a. -/
def rootPlace (t p a : ℕ) : ℕ := Nat.add p (Nat.sub (start (Nat.succ a) (Nat.succ t)) (start a t))

/-- The numbers of a forest. -/
structure Row where
  place : ℕ
  size : ℕ
  trees : ℕ
  /-- the place of the forest without its first root -/
  pre : ℕ
  /-- the place and the number of trees of the forest without its last vertex -/
  trim : ℕ × ℕ
  /-- place and size of the left part and place of the right part of every cut, first the cut with an empty left part -/
  cuts : List (ℕ × ℕ × ℕ)
  /-- For each root that is taken away: does it stand over all other trees? -/
  path : List Bool

/-- The row of the empty forest. -/
def Row.nil : Row := ⟨0, 0, 0, 0, (0, 0), [(0, 0, 0)], []⟩

/-- The cuts under a new first root. The number p counts the trees that become its later siblings in the left part. -/
def rootCuts : ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | p, c :: l => (rootPlace p c.1 c.2.1, Nat.succ c.2.1, c.2.2) :: rootCuts (Nat.succ p) l

/-- The place and the number of trees without the last vertex, under a new first root. -/
def rootTrim (t : ℕ) (r : Row) : ℕ × ℕ :=
  cond (Nat.beq r.size 0) (0, 0)
    (let u := Nat.sub t (Nat.sub r.trees r.trim.2)
    (rootPlace u r.trim.1 (Nat.sub r.size 1), Nat.succ u))

/-- The row of `root t F` from the row of F. -/
def Row.root (t : ℕ) (r : Row) : Row where
  place := rootPlace t r.place r.size
  size := Nat.succ r.size
  trees := Nat.succ t
  pre := r.place
  trim := rootTrim t r
  cuts := (0, 0, rootPlace t r.place r.size) :: rootCuts 0 (r.cuts.drop (Nat.sub r.trees t))
  path := Nat.beq t 0 :: r.path

/-- The rows of the forests with a vertices, in the order of `order a`. -/
def rows : ℕ → List Row
  | 0 => [Row.nil]
  | a + 1 => (List.range (a + 1)).flatMap fun t => ((rows a).filter fun r => Nat.ble t r.trees).map (Row.root t)

/-- The mask before the last opening, from the path of the row and the mask i at the beginning. -/
def walk : ℕ → List Bool → ℕ
  | i, [] => i
  | i, [_] => i
  | i, b :: c :: l =>
    let j := Nat.mod (Nat.succ (Nat.mul 2 i)) 512
    walk (cond b j (Nat.land j (Nat.sub j 1))) (c :: l)

/-- The rows of all forests with fewer than n vertices. -/
def table (n : ℕ) : List Row := (List.range n).flatMap rows

/-! ## Lists of numbers as long numbers -/

/-- The numbers of a list as fields of w bits. -/
def pack (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => x + 2 ^ w * pack w l

/-- Two neighbours become one number. -/
def join2 (w : ℕ) : List ℕ → List ℕ
  | x :: y :: l => Nat.add x (Nat.shiftLeft y w) :: join2 w l
  | l => l

/-- The same number as `pack`, by k rounds of joining neighbours. -/
def packFast : ℕ → ℕ → List ℕ → ℕ
  | 0, w, l => pack w l
  | k + 1, w, l => packFast k (Nat.mul 2 w) (join2 w l)

/-! ## What the rows mean -/

private theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)

theorem start_eq {a t : ℕ} (ha : a ≤ 9) (ht : t ≤ a + 1) : start a t = first a t := by
  have e : (List.range 10).map (fun a => (List.range (a + 2)).map (first a)) = firsts := first_values
  rw [start, ← e]
  simp [List.getD_eq_getElem?_getD, List.getElem?_range (show a < 10 by omega),
    List.getElem?_range (show t < a + 2 by omega)]

theorem place_root_eq {t : ℕ} {F : Domino.Forest} (ht : t ≤ trees F) (hF : size F ≤ 8) :
    place (root t F) = rootPlace t (place F) (size F) := by
  have := trees_le_size F
  change _ = place F + (start (size F + 1) (t + 1) - start (size F) t)
  rw [place_root ht, start_eq (by omega) (by omega), start_eq (by omega) (by omega)]

theorem size_trim (F : Domino.Forest) : size (trim F) = size F - 1 := by
  induction F using trim.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 c f ih => simp only [trim, size] at ih ⊢; omega
  | case4 c d f ih => simp only [trim, size] at ih ⊢; omega

/-- For each root that is taken away, whether it stands over all other trees. -/
def pathOf : Domino.Forest → List Bool
  | .nil => []
  | .node c f => Nat.beq (trees f) 0 :: pathOf (c.join f)
termination_by F => size F
decreasing_by simp only [size, size_join]; omega

theorem pathOf_root {t : ℕ} {F : Domino.Forest} (ht : t ≤ trees F) :
    pathOf (root t F) = Nat.beq t 0 :: pathOf F := by
  rw [root, pathOf, join_front_rear, trees_rear, min_eq_left ht]

/-- The row of a forest. -/
noncomputable def rowOf (F : Domino.Forest) : Row where
  place := place F
  size := size F
  trees := trees F
  pre := place (unroot F)
  trim := (place (trim F), trees (trim F))
  cuts := (cuts F).map fun p => (place p.1, size p.1, place p.2)
  path := pathOf F

theorem rowOf_nil : rowOf .nil = Row.nil := by
  simp [rowOf, Row.nil, size, trees, unroot, trim, cuts, pathOf, place_nil]

private theorem rootCuts_eq {t : ℕ} {F : Domino.Forest} (ht : t ≤ trees F) (hF : size F ≤ 8) (n p : ℕ)
    (h : p + n = t + 1) :
    rootCuts p ((List.range n).reverse.map fun j => (place (front j F), size (front j F), place (rear j F))) =
      (List.range n).reverse.map fun j =>
        (place (root (t - j) (front j F)), size (root (t - j) (front j F)), place (rear j F)) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have small := size_front_rear n F
    have e : p = t - n := by omega
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.map_cons, rootCuts, ih _ (by omega), size_root,
      place_root_eq (by rw [trees_front]; omega) (by omega), ← e]

theorem rowOf_cuts (F : Domino.Forest) : (rowOf F).cuts =
    (List.range (trees F + 1)).reverse.map fun j => (place (front j F), size (front j F), place (rear j F)) := by
  rw [rowOf, cuts_eq, List.map_map]
  rfl

/-- The cut with j trees on the right. -/
theorem rowOf_cut {j : ℕ} {F : Domino.Forest} (h : j ≤ trees F) (d : ℕ × ℕ × ℕ) :
    (rowOf F).cuts.getD (Nat.sub (rowOf F).trees j) d = (place (front j F), size (front j F), place (rear j F)) := by
  have e : trees F + 1 - 1 - (trees F - j) = j := by omega
  change (rowOf F).cuts.getD (trees F - j) d = _
  rw [rowOf_cuts, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_reverse (by simp),
    List.length_range, e, List.getElem?_range (by omega)]
  rfl

theorem rowOf_root {t : ℕ} {F : Domino.Forest} (ht : t ≤ trees F) (hF : size F ≤ 8) :
    rowOf (root t F) = Row.root t (rowOf F) := by
  have hcuts : (rowOf (root t F)).cuts = (Row.root t (rowOf F)).cuts := by
    have drop : (rowOf F).cuts.drop (trees F - t) = (List.range (t + 1)).reverse.map fun j =>
        (place (front j F), size (front j F), place (rear j F)) := by
      have e : trees F + 1 - (trees F - t) = t + 1 := by omega
      rw [rowOf_cuts, ← List.map_drop, List.drop_reverse, List.length_range, e, List.take_range,
        min_eq_left (by omega)]
    change _ = (0, 0, rootPlace t (place F) (size F)) :: rootCuts 0 ((rowOf F).cuts.drop (trees F - t))
    rw [drop, rootCuts_eq ht hF _ _ (Nat.zero_add _), ← place_root_eq ht hF]
    have e : (rowOf (root t F)).cuts = (cuts (root t F)).map fun p => (place p.1, size p.1, place p.2) := rfl
    rw [e, cuts_root ht, List.map_cons, List.map_map]
    rfl
  have htrim : (rowOf (root t F)).trim = rootTrim t (rowOf F) := by
    change (place (trim (root t F)), trees (trim (root t F))) = _
    by_cases h : F = .nil
    · subst h
      rw [trim_root_nil]
      rfl
    · have pos : size F ≠ 0 := fun e => h (trees_eq_zero.1 (Nat.le_zero.1 (e ▸ trees_le_size F)))
      have le := trees_trim_le F
      have u : t - (trees F - trees (trim F)) ≤ trees (trim F) := by omega
      have b : Nat.beq (size F) 0 = false := beq_false pos
      change _ = cond (Nat.beq (size F) 0) (0, 0) (rootPlace (t - (trees F - trees (trim F))) (place (trim F))
        (size F - 1), t - (trees F - trees (trim F)) + 1)
      rw [b, Bool.cond_false, trim_root h ht, place_root_eq u (by rw [size_trim]; omega), trees_root u, size_trim]
  have e : ∀ {r r' : Row}, r.place = r'.place → r.size = r'.size → r.trees = r'.trees → r.pre = r'.pre →
      r.trim = r'.trim → r.cuts = r'.cuts → r.path = r'.path → r = r' := by
    rintro ⟨⟩ ⟨⟩ rfl rfl rfl rfl rfl rfl rfl
    rfl
  exact e (place_root_eq ht hF) (size_root t F) (trees_root ht) (congrArg place (unroot_root t F)) htrim hcuts
    (pathOf_root ht)

theorem rows_eq {a : ℕ} (ha : a ≤ 9) : rows a = (order a).map rowOf := by
  induction a with
  | zero => rw [rows, order, List.map_singleton, rowOf_nil]
  | succ a ih =>
    rw [rows, order, List.map_flatMap]
    refine congrArg (fun e => (List.range (a + 1)).flatMap e) (funext fun t => ?_)
    rw [ih (by omega), List.filter_map, List.map_map, List.map_map]
    have test : ((fun r : Row => Nat.ble t r.trees) ∘ rowOf) = fun F => decide (t ≤ trees F) :=
      funext fun F => by
        rw [Function.comp_apply, Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]
        rfl
    rw [test]
    refine List.map_congr_left fun F hF => ?_
    obtain ⟨mem, ht⟩ := List.mem_filter.1 hF
    exact (rowOf_root (of_decide_eq_true ht) (by rw [mem_order.1 mem]; omega)).symm

/-- **The computed table holds the rows of all forests, in their order.** -/
theorem map_rowOf {n : ℕ} (hn : n ≤ 10) : table n = (List.range (first n 0)).map fun k => rowOf (forestAt k) := by
  have all : table n = (forests n).map rowOf := by
    rw [table, forests, List.map_flatMap]
    refine List.flatMap_congr fun a ha => rows_eq ?_
    have := List.mem_range.1 ha
    omega
  have places : forests n = (List.range (first n 0)).map forestAt := by
    refine List.ext_getElem? fun k => ?_
    rw [first_zero, List.getElem?_map]
    by_cases hk : k < (forests n).length
    · rw [getElem?_forests hk, List.getElem?_range hk]
      rfl
    · rw [List.getElem?_eq_none (not_lt.1 hk), List.getElem?_eq_none (by simpa using hk)]
      rfl
  rw [all, places, List.map_map]
  rfl

/-- The mask before the last opening. -/
theorem before_eq_walk (F : Domino.Forest) (i : Mask) : (before i F).val = walk i.val (pathOf F) := by
  induction h : size F generalizing F i with
  | zero =>
    obtain rfl := trees_eq_zero.1 (Nat.le_zero.1 (h ▸ trees_le_size F))
    rw [pathOf]
    rfl
  | succ n ih =>
    have hF : F ≠ .nil := by rintro rfl; simp [size] at h
    obtain ⟨t, E, ht, rfl⟩ : ∃ t E, t ≤ trees E ∧ root t E = F :=
      ⟨trees F - 1, unroot F, by
        cases F with
        | nil => exact absurd rfl hF
        | node c f => simp only [trees, unroot, trees_join]; omega, root_unroot hF⟩
    rw [size_root] at h
    rw [pathOf_root ht]
    by_cases hE : E = .nil
    · subst hE
      rw [before_root_nil, pathOf]
      rfl
    · obtain ⟨b, l, e⟩ : ∃ b l, pathOf E = b :: l := by
        cases E with
        | nil => exact absurd rfl hE
        | node c f => rw [pathOf]; exact ⟨_, _, rfl⟩
      rw [before_root hE, ih _ _ (by omega), e, walk]
      by_cases h0 : t = 0
      · rw [ite_eq_left h0, h0]
        rfl
      · have b : Nat.beq t 0 = false := beq_false h0
        rw [ite_eq_right h0, b]
        rfl

/-! ## Long numbers from the table -/

theorem pack_range (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : pack w ((List.range n).map f) = fields w f n := by
  induction n generalizing f with
  | zero => simp [pack, fields]
  | succ n ih => rw [List.range_succ_eq_map, List.map_cons, List.map_map, pack, ih, fields_cons]; rfl

theorem pack_join2 (w : ℕ) (l : List ℕ) : pack (2 * w) (join2 w l) = pack w l := by
  induction l using join2.induct with
  | case1 x y l ih =>
    rw [join2, pack, pack, pack, ih]
    change x + y <<< w + _ = _
    rw [Nat.shiftLeft_eq, Nat.two_mul, pow_add]
    ring
  | case2 l h =>
    rw [join2.eq_2 _ _ h]
    match l, h with
    | [], _ => rfl
    | [x], _ => simp [pack]
    | x :: y :: l, h => exact absurd rfl (h x y l)

theorem packFast_eq (k w : ℕ) (l : List ℕ) : packFast k w l = pack w l := by
  induction k generalizing w l with
  | zero => rfl
  | succ k ih => exact (ih _ _).trans (pack_join2 w l)

/-- **A long number from the table has the expected field for every forest.** -/
theorem fields_table {n : ℕ} (hn : n ≤ 10) (k : ℕ) (f : Row → ℕ) :
    packFast k 128 ((table n).map f) = fields 128 (fun k => f (rowOf (forestAt k))) (first n 0) := by
  rw [packFast_eq, map_rowOf hn, List.map_map]
  exact pack_range _ _ _

end Growth1324.Upper
