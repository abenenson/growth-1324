module

public import Growth1324.Upper.Reader

/-! # The order of the forests

`front j F` and `rear j F` cut a forest before its last j trees, and `cuts F` lists these pairs. `root t F` puts a new
first root over all but the last t trees of F, and `unroot` takes the first root away.

The list `order a` has every forest with a vertices once, sorted by the number of trees. It consists of end segments of
`order (a - 1)`, one for each number t, with `root t` applied to them. Written one after another, these lists number all
forests: `forestAt` is the bijection from the numbers to the forests and `place` is its inverse. The first forest with a
vertices and at least t trees has the number `first a t`, and `first` has a simple recursion. So a new first root moves
whole blocks of numbers, by `forestAt_first` and `place_root`. -/

@[expose] public section
open Domino Finset

namespace Growth1324.Upper

/-! ## Trees and cuts -/

/-- The number of trees. -/
def trees : Domino.Forest → ℕ
  | .nil => 0
  | .node _ f => trees f + 1

/-- All but the last j trees. -/
def front (j : ℕ) : Domino.Forest → Domino.Forest
  | .nil => .nil
  | .node c f => if j ≤ trees f then .node c (front j f) else .nil

/-- The last j trees. -/
def rear (j : ℕ) : Domino.Forest → Domino.Forest
  | .nil => .nil
  | .node c f => if j ≤ trees f then rear j f else .node c f

theorem trees_eq_zero {F : Domino.Forest} : trees F = 0 ↔ F = .nil := by
  cases F <;> simp [trees]

theorem trees_join (I J : Domino.Forest) : trees (I.join J) = trees I + trees J := by
  induction I with
  | nil => simp [Domino.Forest.join, trees]
  | node c f _ ih => simp only [Domino.Forest.join, trees, ih]; omega

theorem size_join (I J : Domino.Forest) : size (I.join J) = size I + size J := by
  induction I with
  | nil => simp [Domino.Forest.join, size]
  | node c f _ ih => simp only [Domino.Forest.join, size, ih]; omega

theorem trees_le_size (F : Domino.Forest) : trees F ≤ size F := by
  induction F with
  | nil => exact le_rfl
  | node c f _ ih => simp only [trees, size]; omega

theorem front_of_trees_le {j : ℕ} {F : Domino.Forest} (h : trees F ≤ j) : front j F = .nil := by
  cases F with
  | nil => rfl
  | node c f =>
    simp only [trees] at h
    exact ite_eq_right (by omega)

theorem rear_of_trees_le {j : ℕ} {F : Domino.Forest} (h : trees F ≤ j) : rear j F = F := by
  cases F with
  | nil => rfl
  | node c f =>
    simp only [trees] at h
    exact ite_eq_right (by omega)

theorem join_front_rear (j : ℕ) (F : Domino.Forest) : (front j F).join (rear j F) = F := by
  induction F with
  | nil => rfl
  | node c f _ ih =>
    by_cases h : j ≤ trees f
    · simp only [front, rear, ite_eq_left h, Domino.Forest.join, ih]
    · simp only [front, rear, ite_eq_right h, Domino.Forest.join]

theorem front_join (I J : Domino.Forest) : front (trees J) (I.join J) = I := by
  induction I with
  | nil => exact front_of_trees_le le_rfl
  | node c f _ ih =>
    have h : trees J ≤ trees (f.join J) := by rw [trees_join]; omega
    simp only [Domino.Forest.join, front, ite_eq_left h, ih]

theorem rear_join (I J : Domino.Forest) : rear (trees J) (I.join J) = J := by
  induction I with
  | nil => exact rear_of_trees_le le_rfl
  | node c f _ ih =>
    have h : trees J ≤ trees (f.join J) := by rw [trees_join]; omega
    simp only [Domino.Forest.join, rear, ite_eq_left h, ih]

theorem trees_rear (j : ℕ) (F : Domino.Forest) : trees (rear j F) = min j (trees F) := by
  induction F with
  | nil => simp [rear, trees]
  | node c f _ ih =>
    by_cases h : j ≤ trees f
    · simp only [rear, ite_eq_left h, ih, trees]; omega
    · simp only [rear, ite_eq_right h, trees]; omega

theorem trees_front (j : ℕ) (F : Domino.Forest) : trees (front j F) = trees F - j := by
  have h := congrArg trees (join_front_rear j F)
  rw [trees_join, trees_rear] at h
  omega

theorem size_front_rear (j : ℕ) (F : Domino.Forest) : size (front j F) + size (rear j F) = size F := by
  rw [← size_join, join_front_rear]

/-- Trees to the right of a cut stay to the right of the same cut. -/
theorem front_add (k : ℕ) (I J : Domino.Forest) : front (k + trees J) (I.join J) = front k I := by
  by_cases h : k ≤ trees I
  · have e : I.join J = (front k I).join ((rear k I).join J) := by
      rw [← Domino.Forest.join_assoc, join_front_rear]
    have n : k + trees J = trees ((rear k I).join J) := by rw [trees_join, trees_rear, min_eq_left h]
    rw [e, n, front_join]
  · rw [front_of_trees_le (by rw [trees_join]; omega), front_of_trees_le (by omega)]

theorem rear_add (k : ℕ) (I J : Domino.Forest) : rear (k + trees J) (I.join J) = (rear k I).join J := by
  by_cases h : k ≤ trees I
  · have e : I.join J = (front k I).join ((rear k I).join J) := by
      rw [← Domino.Forest.join_assoc, join_front_rear]
    have n : k + trees J = trees ((rear k I).join J) := by rw [trees_join, trees_rear, min_eq_left h]
    rw [n, congrArg (rear _) e, rear_join]
  · rw [rear_of_trees_le (by rw [trees_join]; omega), rear_of_trees_le (by omega)]

/-- The cuts of F, listed by the number of trees on the right, from all trees to none. -/
theorem cuts_eq (F : Domino.Forest) :
    cuts F = (List.range (trees F + 1)).reverse.map fun j => (front j F, rear j F) := by
  induction F with
  | nil => rfl
  | node c f _ ih =>
    have top : trees (.node c f) ≤ trees f + 1 := le_rfl
    rw [cuts, ih, trees, List.range_succ (n := trees f + 1), List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, front_of_trees_le top, rear_of_trees_le top, List.map_map]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have h : j ≤ trees f := by
      have := List.mem_range.1 (List.mem_reverse.1 hj)
      omega
    simp only [Function.comp_apply, front, rear, ite_eq_left h]

theorem mem_cuts {F : Domino.Forest} {p : Domino.Forest × Domino.Forest} : p ∈ cuts F ↔ p.1.join p.2 = F := by
  rw [cuts_eq, List.mem_map]
  constructor
  · rintro ⟨j, _, rfl⟩
    exact join_front_rear j F
  · rintro rfl
    refine ⟨trees p.2, List.mem_reverse.2 (List.mem_range.2 ?_), ?_⟩
    · rw [trees_join]; omega
    · rw [front_join, rear_join]

/-- A sum over the cuts is a sum over the number of trees on the right. -/
theorem sum_cuts {M : Type*} [AddCommMonoid M] (g : Domino.Forest × Domino.Forest → M) (F : Domino.Forest) :
    ((cuts F).map g).sum = ∑ j ∈ range (trees F + 1), g (front j F, rear j F) := by
  have list (n : ℕ) (e : ℕ → M) : ((List.range n).map e).sum = ∑ j ∈ range n, e j := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  rw [cuts_eq, List.map_map, List.map_reverse, List.sum_reverse, list]
  rfl

/-! ## A new first root -/

/-- A new first root over all but the last t trees. -/
def root (t : ℕ) (F : Domino.Forest) : Domino.Forest := .node (front t F) (rear t F)

/-- The first root is taken away and its children become trees. -/
def unroot : Domino.Forest → Domino.Forest
  | .nil => .nil
  | .node c f => c.join f

theorem root_join (c f : Domino.Forest) : root (trees f) (c.join f) = .node c f := by
  rw [root, front_join, rear_join]

theorem unroot_root (t : ℕ) (F : Domino.Forest) : unroot (root t F) = F := join_front_rear t F

theorem root_unroot {F : Domino.Forest} (h : F ≠ .nil) : root (trees F - 1) (unroot F) = F := by
  cases F with
  | nil => exact absurd rfl h
  | node c f => exact root_join c f

theorem root_injective (t : ℕ) : Function.Injective (root t) := fun E F h => by
  rw [← unroot_root t E, h, unroot_root]

theorem size_root (t : ℕ) (F : Domino.Forest) : size (root t F) = size F + 1 := by
  rw [root, size, size_front_rear]

theorem trees_root {t : ℕ} {F : Domino.Forest} (h : t ≤ trees F) : trees (root t F) = t + 1 := by
  rw [root, trees, trees_rear, min_eq_left h]

/-- A cut of the new forest to the right of the new tree is a cut of the old forest. The new root goes to the left. -/
theorem front_rear_root {j t : ℕ} {F : Domino.Forest} (hj : j ≤ t) (ht : t ≤ trees F) :
    front j (root t F) = root (t - j) (front j F) ∧ rear j (root t F) = rear j F := by
  obtain ⟨I, J, rfl, rfl⟩ : ∃ I J : Domino.Forest, I.join J = F ∧ trees J = j :=
    ⟨front j F, rear j F, join_front_rear j F, by rw [trees_rear]; omega⟩
  obtain ⟨P, Q, rfl, hQ⟩ : ∃ P Q : Domino.Forest, P.join Q = I ∧ trees Q = t - trees J := by
    rw [trees_join] at ht
    exact ⟨front (t - trees J) I, rear (t - trees J) I, join_front_rear _ I, by rw [trees_rear]; omega⟩
  have e : root t ((P.join Q).join J) = (Domino.Forest.node P Q).join J := by
    have n : t = trees (Q.join J) := by rw [trees_join]; omega
    rw [Domino.Forest.join_assoc, n, root_join]
    rfl
  rw [e, front_join, rear_join, front_join, rear_join, ← hQ, root_join]
  exact ⟨rfl, rfl⟩

theorem front_root {j t : ℕ} {F : Domino.Forest} (hj : j ≤ t) (ht : t ≤ trees F) :
    front j (root t F) = root (t - j) (front j F) := (front_rear_root hj ht).1

theorem rear_root {j t : ℕ} {F : Domino.Forest} (hj : j ≤ t) (ht : t ≤ trees F) :
    rear j (root t F) = rear j F := (front_rear_root hj ht).2

/-- The cuts of the new forest: all of it on the right, or a cut of the old forest with at most t trees there. -/
theorem cuts_root {t : ℕ} {F : Domino.Forest} (h : t ≤ trees F) : cuts (root t F) =
    (.nil, root t F) :: (List.range (t + 1)).reverse.map fun j => (root (t - j) (front j F), rear j F) := by
  have n := trees_root h
  rw [cuts_eq, n, List.range_succ (n := t + 1), List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, front_of_trees_le n.le, rear_of_trees_le n.le]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hj : j ≤ t := by
    have := List.mem_range.1 (List.mem_reverse.1 hj)
    omega
  rw [front_root hj h, rear_root hj h]

/-- The first descents of the new forest from those of the old one. -/
theorem H_root (R : Reader) (g t : ℕ) (F : Domino.Forest) (i : Mask) :
    H R g (root t F) i = R.α * H R g F i + D R g (root t F) i := by
  rw [root, H_node, join_front_rear]

/-! ## The forests with a vertices -/

/-- The forests with a vertices, sorted by the number of trees. -/
def order : ℕ → List Domino.Forest
  | 0 => [.nil]
  | a + 1 => (List.range (a + 1)).flatMap fun t => ((order a).filter fun F => t ≤ trees F).map (root t)

theorem mem_order {a : ℕ} {F : Domino.Forest} : F ∈ order a ↔ size F = a := by
  induction a generalizing F with
  | zero => cases F <;> simp [order, size]
  | succ a ih =>
    rw [order, List.mem_flatMap]
    constructor
    · rintro ⟨t, _, hF⟩
      obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hF
      rw [size_root, ih.1 (List.mem_of_mem_filter hE)]
    · intro h
      cases F with
      | nil => simp [size] at h
      | node c f =>
        simp only [size] at h
        have := trees_le_size f
        refine ⟨trees f, List.mem_range.2 (by omega),
          List.mem_map.2 ⟨c.join f, List.mem_filter.2 ⟨?_, ?_⟩, root_join c f⟩⟩
        · rw [ih, size_join]; omega
        · rw [decide_eq_true_eq, trees_join]; omega

theorem trees_of_mem_block {t : ℕ} {l : List Domino.Forest} {F : Domino.Forest}
    (h : F ∈ (l.filter fun F => t ≤ trees F).map (root t)) : trees F = t + 1 := by
  obtain ⟨E, hE, rfl⟩ := List.mem_map.1 h
  exact trees_root (by simpa using (List.mem_filter.1 hE).2)

theorem nodup_order (a : ℕ) : (order a).Nodup := by
  induction a with
  | zero => exact List.nodup_singleton _
  | succ a ih =>
    refine List.nodup_flatMap.2 ⟨fun t _ => (ih.filter _).map (root_injective t), ?_⟩
    refine List.pairwise_lt_range.imp fun {s t} h F hs ht => ?_
    have := trees_of_mem_block hs
    have := trees_of_mem_block ht
    omega

theorem sorted_order (a : ℕ) : (order a).Pairwise fun E F => trees E ≤ trees F := by
  cases a with
  | zero => exact List.pairwise_singleton _ _
  | succ a =>
    refine List.pairwise_flatMap.2 ⟨fun t _ => List.pairwise_of_forall_mem_list fun E hE F hF => ?_,
      List.pairwise_lt_range.imp fun {s t} h E hE F hF => ?_⟩
    · rw [trees_of_mem_block hE, trees_of_mem_block hF]
    · rw [trees_of_mem_block hE, trees_of_mem_block hF]; omega

/-- In a sorted list the large values are an end segment. -/
theorem filter_eq_drop {ι : Type*} (f : ι → ℕ) (t : ℕ) {l : List ι} (h : l.Pairwise fun x y => f x ≤ f y) :
    (l.filter fun x => t ≤ f x) = l.drop (l.countP fun x => f x < t) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.1 h
    by_cases ht : t ≤ f x
    · have all (y) (hy : y ∈ x :: l) : t ≤ f y := by
        obtain rfl | hy := List.mem_cons.1 hy
        · exact ht
        · exact ht.trans (hx y hy)
      rw [List.filter_eq_self.2 fun y hy => decide_eq_true (all y hy),
        List.countP_eq_zero.2 fun y hy => by simpa using all y hy, List.drop_zero]
    · rw [List.filter_cons_of_neg (by simpa using ht), List.countP_cons_of_pos (by simpa using ht),
        List.drop_succ_cons, ih hl]

theorem le_iff_countP_le {ι : Type*} (f : ι → ℕ) (t : ℕ) {l : List ι} (h : l.Pairwise fun x y => f x ≤ f y)
    {i : ℕ} {x : ι} (hx : l[i]? = some x) : t ≤ f x ↔ (l.countP fun x => f x < t) ≤ i := by
  induction l generalizing i with
  | nil => simp at hx
  | cons y l ih =>
    obtain ⟨hy, hl⟩ := List.pairwise_cons.1 h
    by_cases ht : t ≤ f y
    · have all (z) (hz : z ∈ y :: l) : t ≤ f z := by
        obtain rfl | hz := List.mem_cons.1 hz
        · exact ht
        · exact ht.trans (hy z hz)
      rw [List.countP_eq_zero.2 fun z hz => by simpa using all z hz]
      exact iff_of_true (all x (List.mem_of_getElem? hx)) (Nat.zero_le i)
    · rw [List.countP_cons_of_pos (by simpa using ht)]
      cases i with
      | zero =>
        obtain rfl : y = x := by simpa using hx
        exact iff_of_false ht (by omega)
      | succ i => rw [ih hl (by simpa using hx)]; omega

/-- How many forests with a vertices have fewer than t trees. -/
def fewer (a t : ℕ) : ℕ := (order a).countP fun F => trees F < t

/-- Each part of the list is an end segment of the list before it. -/
theorem order_succ (a : ℕ) :
    order (a + 1) = (List.range (a + 1)).flatMap fun t => ((order a).drop (fewer a t)).map (root t) := by
  rw [order]
  refine congrArg (fun e => (List.range (a + 1)).flatMap e) (funext fun t => ?_)
  rw [filter_eq_drop trees t (sorted_order a), fewer]

/-- The part with t + 1 trees starts at the place `fewer (a + 1) (t + 1)`. -/
theorem order_split {a t : ℕ} (h : t ≤ a) : ∃ L M,
    order (a + 1) = L ++ (((order a).drop (fewer a t)).map (root t) ++ M) ∧
    L.length = fewer (a + 1) (t + 1) ∧ fewer (a + 1) (t + 2) = L.length + ((order a).length - fewer a t) := by
  let block (t : ℕ) := ((order a).filter fun F => t ≤ trees F).map (root t)
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
  have e : order (a + 1) = (List.range t).flatMap block ++ (block t ++
      ((List.range b).map fun k => t + (k + 1)).flatMap block) := by
    have r : List.range (a + 1) = List.range t ++ t :: (List.range b).map fun k => t + (k + 1) := by
      rw [hb, Nat.add_assoc, List.range_add, List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    rw [order, r, List.flatMap_append, List.flatMap_cons]
  have low (F) (hF : F ∈ (List.range t).flatMap block) : trees F < t + 1 := by
    obtain ⟨s, hs, hF⟩ := List.mem_flatMap.1 hF
    rw [trees_of_mem_block hF]
    exact Nat.succ_lt_succ (List.mem_range.1 hs)
  have high (F) (hF : F ∈ ((List.range b).map fun k => t + (k + 1)).flatMap block) : t + 2 ≤ trees F := by
    obtain ⟨s, hs, hF⟩ := List.mem_flatMap.1 hF
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hs
    rw [trees_of_mem_block hF]
    omega
  have mid (F) (hF : F ∈ block t) : trees F = t + 1 := trees_of_mem_block hF
  have cut : block t = ((order a).drop (fewer a t)).map (root t) :=
    congrArg (List.map (root t)) (filter_eq_drop trees t (sorted_order _))
  refine ⟨_, _, cut ▸ e, ?_, ?_⟩
  · rw [fewer, e, List.countP_append, List.countP_append,
      List.countP_eq_length.2 fun F hF => decide_eq_true (low F hF),
      List.countP_eq_zero.2 fun F hF => by simpa using (mid F hF).ge,
      List.countP_eq_zero.2 fun F hF => by have := high F hF; simp only [decide_eq_true_eq]; omega]
    rfl
  · rw [fewer, e, List.countP_append, List.countP_append,
      List.countP_eq_length.2 fun F hF => decide_eq_true ((low F hF).trans (Nat.lt_succ_self _)),
      List.countP_eq_length.2 fun F hF => by have := mid F hF; simp only [decide_eq_true_eq]; omega,
      List.countP_eq_zero.2 fun F hF => by have := high F hF; simp only [decide_eq_true_eq]; omega,
      cut, List.length_map, List.length_drop]
    rfl

/-! ## The numbers of the forests -/

/-- All forests with fewer than n vertices. -/
def forests (n : ℕ) : List Domino.Forest := (List.range n).flatMap order

theorem forests_succ (n : ℕ) : forests (n + 1) = forests n ++ order n := by
  rw [forests, forests, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem mem_forests {n : ℕ} {F : Domino.Forest} : F ∈ forests n ↔ size F < n := by
  simp [forests, mem_order]

theorem nodup_forests (n : ℕ) : (forests n).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun a _ => nodup_order a, List.pairwise_lt_range.imp fun {a b} h F ha hb => ?_⟩
  have := mem_order.1 ha
  have := mem_order.1 hb
  omega

theorem order_length_pos (a : ℕ) : 0 < (order a).length := by
  have ex (a : ℕ) : ∃ F, size F = a := by
    induction a with
    | zero => exact ⟨.nil, rfl⟩
    | succ a ih =>
      obtain ⟨F, rfl⟩ := ih
      exact ⟨root 0 F, size_root 0 F⟩
  obtain ⟨F, hF⟩ := ex a
  exact List.length_pos_of_mem (mem_order.2 hF)

theorem le_length_forests (n : ℕ) : n ≤ (forests n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have := order_length_pos n
    rw [forests_succ, List.length_append]
    omega

/-- The forest with the number k. -/
def forestAt (k : ℕ) : Domino.Forest := (forests (k + 1)).getD k .nil

/-- The number of the forest F. -/
def place (F : Domino.Forest) : ℕ := (forests (size F + 1)).idxOf F

theorem getElem?_forests_of_le {m n k : ℕ} (h : m ≤ n) (hk : k < (forests m).length) :
    (forests n)[k]? = (forests m)[k]? := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [forests, List.range_add, List.flatMap_append]
  exact List.getElem?_append_left hk

theorem getElem?_forests {n k : ℕ} (hk : k < (forests n).length) : (forests n)[k]? = some (forestAt k) := by
  have h : k < (forests (k + 1)).length := le_length_forests (k + 1)
  have e : (forests (k + 1))[k]? = some (forestAt k) := by
    rw [forestAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  obtain hn | hn := le_total n (k + 1)
  · rw [← getElem?_forests_of_le hn hk, e]
  · rw [getElem?_forests_of_le hn h, e]

theorem place_lt_length (F : Domino.Forest) : place F < (forests (size F + 1)).length :=
  List.idxOf_lt_length_of_mem (mem_forests.2 (Nat.lt_succ_self _))

theorem forestAt_place (F : Domino.Forest) : forestAt (place F) = F := by
  have h := getElem?_forests (place_lt_length F)
  rw [List.getElem?_eq_getElem (place_lt_length F)] at h
  rw [← Option.some.inj h]
  exact List.getElem_idxOf _

theorem forestAt_injective : Function.Injective forestAt := fun j k h => by
  have hj : j < (forests (max j k + 1)).length := lt_of_lt_of_le (by omega) (le_length_forests _)
  have hk : k < (forests (max j k + 1)).length := lt_of_lt_of_le (by omega) (le_length_forests _)
  exact ((nodup_forests _).getElem?_inj hj).1 (by rw [getElem?_forests hj, getElem?_forests hk, h])

theorem place_forestAt (k : ℕ) : place (forestAt k) = k := forestAt_injective (forestAt_place _)

/-- The numbers and the forests correspond to each other. -/
def forestEquiv : ℕ ≃ Domino.Forest := ⟨forestAt, place, place_forestAt, forestAt_place⟩

theorem forestAt_bijective : Function.Bijective forestAt := forestEquiv.bijective

/-! ## Where the parts begin -/

/-- The number of the first forest with a vertices and at least t trees. -/
def first (a t : ℕ) : ℕ := (forests a).length + fewer a t

theorem fewer_zero (a : ℕ) : fewer a 0 = 0 := by simp [fewer]

theorem first_zero (a : ℕ) : first a 0 = (forests a).length := by rw [first, fewer_zero, Nat.add_zero]

theorem fewer_of_lt {a t : ℕ} (h : a < t) : fewer a t = (order a).length :=
  List.countP_eq_length.2 fun F hF => decide_eq_true (((trees_le_size F).trans (mem_order.1 hF).le).trans_lt h)

/-- Beyond the largest number of trees comes the next size. -/
theorem first_of_lt {a t : ℕ} (h : a < t) : first a t = first (a + 1) 0 := by
  rw [first, fewer_of_lt h, first_zero, forests_succ, List.length_append]

theorem first_zero_zero : first 0 0 = 0 := rfl

theorem first_zero_succ (t : ℕ) : first 0 (t + 1) = 1 := by
  rw [first_of_lt (Nat.succ_pos t), ← first_of_lt Nat.one_pos]
  rfl

theorem first_succ_zero (a : ℕ) : first (a + 1) 0 = first a (a + 1) := (first_of_lt (Nat.lt_succ_self a)).symm

/-- Only the empty forest has no tree. -/
theorem first_succ_one (a : ℕ) : first (a + 1) 1 = first a (a + 1) := by
  have none : fewer (a + 1) 1 = 0 := List.countP_eq_zero.2 fun F hF => by
    have : trees F ≠ 0 := fun h => by
      rw [trees_eq_zero.1 h] at hF
      simpa [size] using mem_order.1 hF
    simp only [decide_eq_true_eq]
    omega
  rw [← first_succ_zero, first, first_zero, none, Nat.add_zero]

/-- The part with t + 1 trees is as long as the end segment that it copies. -/
theorem first_succ_succ (a t : ℕ) :
    first (a + 1) (t + 2) = first (a + 1) (t + 1) + (first a (a + 1) - first a t) := by
  obtain h | h := le_or_gt t a
  · obtain ⟨L, M, -, hL, e⟩ := order_split h
    rw [first, e, hL, first, first, first, fewer_of_lt (Nat.lt_succ_self a)]
    omega
  · rw [first_of_lt (by omega : a + 1 < t + 2), first_of_lt (by omega : a + 1 < t + 1), first_of_lt h,
      first_succ_zero a]
    omega

theorem first_mono (a : ℕ) {s t : ℕ} (h : s ≤ t) : first a s ≤ first a t :=
  Nat.add_le_add_left (List.countP_mono_left fun F _ hF => by
    simp only [decide_eq_true_eq] at hF ⊢
    omega) _

theorem first_le (a t : ℕ) : first a t ≤ first (a + 1) 0 := by
  rw [← first_of_lt (by omega : a < a + 1 + t)]
  exact first_mono a (by omega)

theorem size_forestAt {a k : ℕ} : size (forestAt k) < a ↔ k < first a 0 := by
  rw [first_zero, ← mem_forests]
  constructor
  · intro h
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
    have := getElem?_forests hj
    rw [List.getElem?_eq_getElem hj, e] at this
    exact forestAt_injective (Option.some.inj this) ▸ hj
  · exact fun h => List.mem_of_getElem? (getElem?_forests h)

theorem place_lt {a : ℕ} {F : Domino.Forest} : place F < first a 0 ↔ size F < a := by
  rw [← size_forestAt, forestAt_place]

/-- A statement about all forests with fewer than n vertices is a statement about their numbers. -/
theorem forall_forests {n : ℕ} {P : Domino.Forest → Prop} :
    (∀ F, size F < n → P F) ↔ ∀ k < first n 0, P (forestAt k) :=
  ⟨fun h _ hk => h _ (size_forestAt.2 hk), fun h F hF => forestAt_place F ▸ h _ (place_lt.2 hF)⟩

theorem getElem?_order (a i : ℕ) (h : i < (order a).length) :
    (order a)[i]? = some (forestAt (first a 0 + i)) := by
  have hk : first a 0 + i < (forests (a + 1)).length := by
    rw [first_zero, forests_succ, List.length_append]
    omega
  rw [← getElem?_forests hk, forests_succ, first_zero, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-- Within one size the numbers are sorted by the number of trees. -/
theorem first_le_iff {k t : ℕ} : first (size (forestAt k)) t ≤ k ↔ t ≤ trees (forestAt k) := by
  generalize ha : size (forestAt k) = a
  have low : first a 0 ≤ k := not_lt.1 fun h => (size_forestAt.2 h).ne ha
  have high : k < first (a + 1) 0 := size_forestAt.1 (ha ▸ Nat.lt_succ_self _)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le low
  have hi : i < (order a).length := by
    rw [first_succ_zero, first_zero, first, fewer_of_lt (Nat.lt_succ_self a)] at high
    omega
  rw [le_iff_countP_le trees t (sorted_order a) (getElem?_order a i hi), first, first_zero, fewer]
  omega

theorem first_le_place {t : ℕ} {F : Domino.Forest} : first (size F) t ≤ place F ↔ t ≤ trees F := by
  have := first_le_iff (k := place F) (t := t)
  rwa [forestAt_place] at this

/-- An end segment with a vertices goes to the part with a + 1 vertices and t + 1 trees, all by the same distance. -/
theorem forestAt_first {a t i : ℕ} (h : first a t + i < first (a + 1) 0) :
    forestAt (first (a + 1) (t + 1) + i) = root t (forestAt (first a t + i)) := by
  have ht : t ≤ a := by
    by_contra ht
    rw [first_of_lt (not_le.1 ht)] at h
    omega
  obtain ⟨L, M, e, hL, -⟩ := order_split ht
  have hi : fewer a t + i < (order a).length := by
    rw [first_succ_zero, first, first, fewer_of_lt (Nat.lt_succ_self a)] at h
    omega
  have hb : i < (((order a).drop (fewer a t)).map (root t)).length := by
    rw [List.length_map, List.length_drop]
    omega
  have hj : fewer (a + 1) (t + 1) + i < (order (a + 1)).length := by
    rw [e, List.length_append, List.length_append, hL]
    omega
  have key : (order (a + 1))[fewer (a + 1) (t + 1) + i]? = some (root t (forestAt (first a t + i))) := by
    rw [e, ← hL, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left hb, List.getElem?_map, List.getElem?_drop, getElem?_order a _ hi, first_zero, first,
      Nat.add_assoc]
    rfl
  rw [getElem?_order _ _ hj] at key
  rw [← Option.some.inj key, first_zero, first, Nat.add_assoc]

/-- The number of a forest with a new first root. -/
theorem place_root {t : ℕ} {F : Domino.Forest} (h : t ≤ trees F) :
    place (root t F) = place F + (first (size F + 1) (t + 1) - first (size F) t) := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (first_le_place.2 h)
  have up : first (size F) t ≤ first (size F + 1) (t + 1) :=
    (first_le _ _).trans (first_mono _ (Nat.zero_le _))
  have e := forestAt_first (a := size F) (t := t) (i := i) (hi ▸ place_lt.2 (Nat.lt_succ_self _))
  rw [← hi, forestAt_place] at e
  rw [← e, place_forestAt]
  omega

theorem place_nil : place .nil = 0 := rfl

theorem forestAt_zero : forestAt 0 = .nil := rfl

/-- The beginnings of the parts up to nine vertices. Row a has the numbers `first a 0`, …, `first a (a + 1)`. -/
theorem first_values : ((List.range 10).map fun a => (List.range (a + 2)).map (first a)) =
    [[0, 1], [1, 1, 2], [2, 2, 3, 4], [4, 4, 6, 8, 9], [9, 9, 14, 19, 22, 23], [23, 23, 37, 51, 60, 64, 65],
      [65, 65, 107, 149, 177, 191, 196, 197], [197, 197, 329, 461, 551, 599, 619, 625, 626],
      [626, 626, 1055, 1484, 1781, 1946, 2021, 2048, 2055, 2056],
      [2056, 2056, 3486, 4916, 5917, 6489, 6764, 6874, 6909, 6917, 6918]] := by
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, first_zero_zero, first_zero_succ,
    first_succ_zero, first_succ_one, first_succ_succ, Nat.reduceAdd, Nat.reduceSub]

end Growth1324.Upper
