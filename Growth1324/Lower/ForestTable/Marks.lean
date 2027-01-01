module

public import Growth1324.Lower.ForestTable.Forests
public import Growth1324.Lower.RoundedParents.Intervals
public import Growth1324.Lower.ProductRows.Packed
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-!
# Marked vertices by number

`parents` and `posts` compute the ancestors and the subtrees of a forest from its number. With them, `markTest` shows
that the entries of a page of `Store.marks` are different choices of marked vertices. So the number in `marked` is at
most the number of the choices that give a certain forest.
-/

namespace Growth1324.Lower.ForestTable
open TreeGaps ProductRows ProductRows.Table Growth1324.Forest.Trace
open MaskedJoins (node Eligible Required Fits Post half_node projected parentRank)
open RoundedParents (shift)
open Growth1324.Forest.Cuts (rank)

theorem above_eq (l r : List ℕ) :
    above' l r = 0 :: (l.map Nat.succ ++ r.map (shift (Nat.succ l.length))) := rfl

theorem ascending_iff (l : List ℕ) (x : ℕ) : ascending l x = true ↔ (x :: l).Pairwise (· < ·) := by
  induction l generalizing x with
  | nil => simp [ascending]
  | cons y l ih =>
    have e : ascending (y :: l) x = (Nat.ble (x + 1) y && ascending l y) := rfl
    rw [e, Bool.and_eq_true, ih, Nat.ble_eq, List.pairwise_cons (a := x)]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨List.forall_mem_cons.mpr ⟨a, fun z m => (Nat.lt_of_succ_le a).trans (List.rel_of_pairwise_cons b m)⟩, b⟩
    · rintro ⟨a, b⟩
      exact ⟨a y List.mem_cons_self, b⟩

theorem ascending_nodup {l : List ℕ} {x : ℕ} (h : ascending l x = true) : l.Nodup :=
  ((List.pairwise_cons.mp ((ascending_iff l x).mp h)).2).imp fun a => a.ne

/-! ## The two lists -/

theorem parents_cons (A B : Forest) :
    (List.range (size (node A :: B))).map (parentRank (node A :: B)) =
      above' ((List.range (size A)).map (parentRank A)) ((List.range (size B)).map (parentRank B)) := by
  have sz : size (node A :: B) = size A + 1 + size B := by rw [size_cons, half_node]
  have one : size [node A] = size A + 1 := by rw [size_cons, half_node]; rfl
  rw [sz, above_eq, List.length_map, List.length_range, List.range_add, List.range_succ_eq_map, List.map_append,
    List.map_cons, List.cons_append]
  refine congrArg₂ List.cons rfl (congrArg₂ (· ++ ·) ?_ ?_)
  · rw [List.map_map, List.map_map]
    refine List.map_congr_left fun n h => ?_
    exact RoundedParents.parent_child B (List.mem_range.mp h)
  · rw [List.map_map, List.map_map]
    refine List.map_congr_left fun n h => ?_
    have := RoundedParents.parent_right [node A] (List.mem_range.mp h)
    rw [one] at this
    exact this

theorem post_frame {F G : Forest} {q l : ℕ} (p : Post F q l) (u v : Bits) (eq : row G = u ++ row F ++ v) :
    Post G (u.count false + q) (u.count false + l) := by
  obtain ⟨i, j, h, rfl, rfl⟩ := p
  have step (k : ℕ) (hk : k ≤ (row F).length) :
      rank (row G) false (u.length + k) = u.count false + rank (row F) false k := by
    rw [eq, rank, List.append_assoc, List.take_length_add_append, List.take_append_of_le_length hk, List.count_append]
  exact ⟨_, _, eq.symm ▸ Growth1324.Forest.Cuts.pair_shift u v h, step i (h.lt.trans h.bound).le,
    step j h.bound.le⟩

theorem posts_cons (A B : Forest) {l r : List ℕ} (la : l.length = size A) (lb : r.length = size B)
    (a : ∀ i q, l[i]? = some q → Post A q i) (b : ∀ i q, r[i]? = some q → Post B q i) :
    (before l r).length = size (node A :: B) ∧ ∀ i q, (before l r)[i]? = some q → Post (node A :: B) q i := by
  have sz : size (node A :: B) = size A + 1 + size B := by rw [size_cons, half_node]
  refine ⟨by rw [sz, before]; simp [la, lb]; omega, fun i q e => ?_⟩
  rcases lt_trichotomy i (size A) with lt | rfl | lt
  · rw [before, List.getElem?_append_left (by omega)] at e
    have p := post_frame (MaskedJoins.post_inner (a i q e)) [] (row B) (G := node A :: B)
      (by simp [row_cons, show row [] = [] from rfl])
    simpa using p
  · rw [before, List.getElem?_append_right (by omega), la, Nat.sub_self, List.getElem?_cons_zero] at e
    obtain rfl := Option.some.inj e
    exact MaskedJoins.post_root A B
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt lt
    rw [before, List.getElem?_append_right (by omega), la, show size A + k + 1 - size A = k + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_map] at e
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp e
    have p := post_frame (b k x hx) (row [node A]) [] (G := node A :: B)
      (by simp [row_cons, show row [] = [] from rfl])
    rw [row_count, size_cons, half_node, show size [] = 0 from rfl] at p
    convert p using 1
    omega

namespace Store.Catalog
variable {s : Store} (v : s.Catalog) {i : ℕ}
include v

theorem parents_ok (n : ℕ) (hi : i < 626) (b : mass i ≤ n) :
    s.parents n i = (List.range (size (s.forest i))).map (parentRank (s.forest i)) := by
  induction n generalizing i with
  | zero =>
    have z : i = 0 := by unfold mass at b; split_ifs at b <;> omega
    subst i
    rw [forest_zero]
    rfl
  | succ n ih =>
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · rw [forest_zero]; rfl
    obtain ⟨a, b', sz, _⟩ := v.parts pos hi
    rw [v.view pos hi, parents_cons, ← ih (i := s.hd i) (by omega) (by omega), ← ih (i := s.tl i) (by omega) (by omega)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rfl

theorem posts_ok (n : ℕ) (hi : i < 626) (b : mass i ≤ n) : (s.posts n i).length = size (s.forest i) ∧
    ∀ l q, (s.posts n i)[l]? = some q → Post (s.forest i) q l := by
  induction n generalizing i with
  | zero =>
    have z : i = 0 := by unfold mass at b; split_ifs at b <;> omega
    subst i
    rw [forest_zero]
    exact ⟨rfl, fun l q e => by cases e⟩
  | succ n ih =>
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · rw [forest_zero]
      exact ⟨rfl, fun l q e => by cases e⟩
    obtain ⟨a, b', sz, _⟩ := v.parts pos hi
    obtain ⟨x, y⟩ := ih (i := s.hd i) (by omega) (by omega)
    obtain ⟨z, w⟩ := ih (i := s.tl i) (by omega) (by omega)
    rw [v.view pos hi]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    exact posts_cons _ _ x z y w

end Store.Catalog

/-! ## One choice -/

theorem bits_length (n m : ℕ) : (bits n m).length = n := by simp [bits]

theorem bits_succ (n w : ℕ) : bits (n + 1) w = w.testBit 0 :: bits n (w >>> 1) := by
  rw [bits, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  rw [Function.comp_apply, Nat.testBit_shiftRight, Nat.add_comm]

theorem bits_get (n m i : ℕ) : (bits n m)[i]? = if i < n then some (m.testBit i) else none := by
  rw [bits, List.getElem?_map]
  split
  · rw [List.getElem?_range ‹_›]; rfl
  · rw [List.getElem?_eq_none (by simpa using ‹¬ i < n›)]; rfl

theorem counts_ok : ∀ m < 128, ∀ p ≤ 7, field 3 counts (Nat.land m (2 ^ p - 1)) = (bits p m).count true := by
  decide +kernel

section
variable (table m p : ℕ) (ps : List ℕ) (e : ℕ) {w : ℕ}

theorem fit_even (h : Nat.land w 1 = 0) (qs : List ℕ) : fit table m (p :: ps) e w qs =
    (Nat.beq p 0 && (Nat.beq e 0 && fit table m ps e (w >>> 1) qs)) := by
  change (Nat.rec (motive := fun _ => Bool) _ _ (Nat.land w 1) : Bool) = _
  rw [h]
  rfl

theorem fit_odd (h : Nat.land w 1 = 1) (q : ℕ) (qs : List ℕ) : fit table m (p :: ps) e w (q :: qs) =
    (Nat.ble (field 3 table (Nat.land m (2 ^ p - 1))) q &&
      fit table m ps (if p = 0 then e - 1 else e) (w >>> 1) qs) := by
  change (Nat.rec (motive := fun _ => Bool) _ _ (Nat.land w 1) : Bool) = _
  rw [h]
  cases p <;> rfl

theorem fit_none (h : Nat.land w 1 = 1) : fit table m (p :: ps) e w [] = false := by
  change (Nat.rec (motive := fun _ => Bool) _ _ (Nat.land w 1) : Bool) = _
  rw [h]
  rfl

end

/-- What the test `fit` says about the marks. -/
theorem fit_spec {m : ℕ} (ps : List ℕ) (e w : ℕ) (qs : List ℕ) (h : fit counts m ps e w qs = true) :
    w < 2 ^ ps.length ∧ (bits ps.length w).count true = qs.length ∧
    (∀ i p, ps[i]? = some p → w.testBit i = true → ∃ q, qs[(bits i w).count true]? = some q ∧
      field 3 counts (Nat.land m (2 ^ p - 1)) ≤ q) ∧
    ∀ i p, ps[i]? = some p → w.testBit i = false → p = 0 ∧ e ≤ (ps.take i).count 0 := by
  induction ps generalizing e w qs with
  | nil =>
    have t : (Nat.beq w 0 && List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) qs) = true := h
    rw [Bool.and_eq_true, Nat.beq_eq] at t
    obtain ⟨rfl, t⟩ := t
    cases qs with
    | nil => exact ⟨by simp, by simp [bits], by simp, by simp⟩
    | cons => cases t
  | cons p ps ih =>
    have low : Nat.land w 1 = if w.testBit 0 then 1 else 0 := by
      change w &&& 1 = _
      rw [Nat.and_one_is_mod, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one w with e | e <;> simp [e]
    have half (x : ℕ) (lt : w >>> 1 < 2 ^ x) : w < 2 ^ (x + 1) := by
      rw [Nat.shiftRight_eq_div_pow, pow_one] at lt
      rw [pow_succ]
      omega
    have next (i : ℕ) : w.testBit (i + 1) = (w >>> 1).testBit i := by rw [Nat.testBit_shiftRight, Nat.add_comm]
    cases b : w.testBit 0 with
    | false =>
      rw [b, ite_eq_right Bool.false_ne_true] at low
      rw [fit_even _ _ _ _ _ low, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
      obtain ⟨rfl, rfl, t⟩ := h
      obtain ⟨x, y, z, u⟩ := ih _ _ _ t
      refine ⟨half _ x, by rw [List.length_cons, bits_succ, b]; simpa using y, fun i p' g k => ?_, fun i p' g k => ?_⟩
      · cases i with
        | zero => rw [b] at k; cases k
        | succ i =>
          rw [bits_succ, b]
          simpa using z i p' (by simpa using g) (by rwa [← next])
      · cases i with
        | zero => exact ⟨by simpa using g.symm, Nat.zero_le _⟩
        | succ i => exact ⟨(u i p' (by simpa using g) (by rwa [← next])).1, Nat.zero_le _⟩
    | true =>
      rw [b, ite_eq_left rfl] at low
      cases qs with
      | nil => rw [fit_none _ _ _ _ _ low] at h; cases h
      | cons q qs =>
        rw [fit_odd _ _ _ _ _ low, Bool.and_eq_true, Nat.ble_eq] at h
        obtain ⟨le, t⟩ := h
        obtain ⟨x, y, z, u⟩ := ih _ _ _ t
        refine ⟨half _ x, by rw [List.length_cons, bits_succ, b]; simpa using y, fun i p' g k => ?_, fun i p' g k => ?_⟩
        · cases i with
          | zero =>
            obtain rfl : p = p' := by simpa using g
            exact ⟨q, by simp [bits], le⟩
          | succ i =>
            rw [bits_succ, b]
            simpa using z i p' (by simpa using g) (by rwa [← next])
        · cases i with
          | zero => rw [b] at k; cases k
          | succ i =>
            obtain ⟨c, d⟩ := u i p' (by simpa using g) (by rwa [← next])
            refine ⟨c, ?_⟩
            rw [List.take_succ_cons, List.count_cons]
            by_cases z : p = 0
            · rw [ite_eq_left z] at d
              rw [ite_eq_left (by simp [z])]
              omega
            · rw [ite_eq_right z] at d
              omega

/-- The vertices that need a mark, from the list of the parents. -/
theorem required_of (I : Forest) (e : ℕ) (b : Bits) (len : b.length = size I)
    (h : ∀ i < size I, b[i]? = some false → parentRank I i = 0 ∧
      e ≤ (((List.range (size I)).map (parentRank I)).take i).count 0) : Required I e b := by
  induction I generalizing e b with
  | nil => trivial
  | cons x H ih =>
    obtain ⟨A, rfl⟩ : ∃ A, x = node A := ⟨_, (MaskedJoins.node_children x).symm⟩
    have sz : size (node A :: H) = size A + 1 + size H := by rw [size_cons, half_node]
    rw [sz, ← sz, parents_cons] at h
    refine ⟨fun k lt c => ?_, ih (e - 1) _ (by rw [List.length_drop, len, sz, half_node]; omega) fun i hi g => ?_⟩
    · rw [half_node] at lt
      have in' : k < b.length := by omega
      rw [List.getElem?_eq_getElem in', Option.some.injEq]
      by_contra no
      obtain ⟨p, q⟩ := h k (by omega) (by rw [List.getElem?_eq_getElem in', Bool.eq_false_of_not_eq_true no])
      cases k with
      | zero =>
        rw [List.take_zero, List.count_nil] at q
        omega
      | succ k =>
        have := (RoundedParents.parent_child H (by omega : k < size A)).symm.trans p
        omega
    · rw [List.getElem?_drop, half_node] at g
      obtain ⟨p, q⟩ := h (size A + 1 + i) (by omega) g
      have one : size [node A] = size A + 1 := by rw [size_cons, half_node]; rfl
      have par : parentRank (node A :: H) (size A + 1 + i) = shift (size A + 1) (parentRank H i) := by
        have := RoundedParents.parent_right [node A] hi
        rw [one] at this
        exact this
      have zero (k n : ℕ) : shift (k + 1) n = 0 ↔ n = 0 := by unfold shift; split <;> omega
      rw [par, zero] at p
      refine ⟨p, ?_⟩
      have cnt (l : List ℕ) : (l.map (shift (size A + 1))).count 0 = l.count 0 := by
        induction l with
        | nil => rfl
        | cons n l ih =>
          rw [List.map_cons, List.count_cons, List.count_cons, ih]
          exact congrArg _ (if_congr (by simpa using zero _ n) rfl rfl)
      have suc (l : List ℕ) : (l.map Nat.succ).count 0 = 0 := List.count_eq_zero.mpr (by simp)
      rw [above_eq, List.length_map, List.length_range, show size A + 1 + i = size A + i + 1 by omega, List.take_succ_cons,
        List.count_cons_self, List.take_append, List.length_map, List.length_map, List.length_range,
        Nat.add_sub_cancel_left, List.count_append, List.take_of_length_le (by simp), suc, ← List.map_take, cnt] at q
      omega

/-- A mask that passes the test is a choice of marked vertices with the given forest. -/
theorem fit_eligible {I D : Forest} {e m : ℕ} {qs : List ℕ} (small : size I ≤ 7) (len : qs.length = size D)
    (post : ∀ l q, qs[l]? = some q → Post D q l)
    (h : fit counts m ((List.range (size I)).map (parentRank I)) e m qs = true) :
    m < 2 ^ size I ∧ Eligible I e (bits (size I) m) D := by
  obtain ⟨lt, cnt, yes, no⟩ := fit_spec _ _ _ _ h
  rw [List.length_map, List.length_range] at lt cnt
  have get (i : ℕ) (hi : i < size I) :
      ((List.range (size I)).map (parentRank I))[i]? = some (parentRank I i) := by simp [hi]
  refine ⟨lt, bits_length _ _, cnt.trans len, required_of I e _ (bits_length _ _) fun i hi g => ?_, ?_⟩
  · rw [bits_get, ite_eq_left hi, Option.some.injEq] at g
    exact no i _ (get i hi) g
  · intro l n q occ p
    obtain ⟨at', num⟩ := occ_iff.mp occ
    have hn : n < size I := by
      have := (List.getElem?_eq_some_iff.mp at').1
      rwa [bits_length] at this
    rw [bits_get, ite_eq_left hn, Option.some.injEq] at at'
    have cut (k : ℕ) (hk : k ≤ size I) : (bits (size I) m).take k = bits k m := by
      rw [bits, ← List.map_take, List.take_range, Nat.min_eq_left hk, bits]
    rw [cut n hn.le] at num
    obtain ⟨q', e', le⟩ := yes n _ (get n hn) at'
    rw [num] at e'
    obtain rfl := MaskedJoins.post_unique (post l q' e') p
    have bd : parentRank I n ≤ n := RoundedParents.parent_le I n
    rw [counts_ok m (lt.trans_le (Nat.pow_le_pow_right (by decide) small)) _ (by omega)] at le
    rw [projected, rank, cut _ (by omega)]
    exact le

theorem bits_inj {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : bits n a = bits n b) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases lt : i < n
  · have := congrArg (fun l => l[i]?) h
    simpa only [bits_get, ite_eq_left lt, Option.some.injEq] using this
  · have le : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (le_of_not_gt lt)
    rw [Nat.testBit_lt_two_pow (ha.trans_le le), Nat.testBit_lt_two_pow (hb.trans_le le)]

/-! ## All choices of a page -/

open scoped Classical in
theorem Store.Catalog.marked_le {s : Store} (v : s.Catalog) {f e d : ℕ} (hf : f < 626) (h : s.markTest counts f e = true)
    {I D : Forest} (hI : s.forest f = I) (hD : s.forest d = D) (hd : d < 626) :
    s.marked f e d ≤ (Finset.univ.filter fun c : MaskedJoins.Choices I e => c.2.val = D).card := by
  subst hI hD
  rw [Store.markTest, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨short, h⟩ := h
  have facts : (s.entries f e).Nodup ∧ ∀ w ∈ s.entries f e, Nat.land w 1023 < 626 ∧
      fit counts (w >>> 10) (s.parents 7 f) e (w >>> 10) (s.posts 7 (Nat.land w 1023)) = true := by
    cases l : s.entries f e with
    | nil => simp
    | cons x l' =>
      rw [l] at h
      have h : (ascending l' x && every _ (x :: l')) = true := h
      rw [Bool.and_eq_true, every_iff] at h
      refine ⟨((ascending_iff l' x).mp h.1).imp fun a => a.ne, fun w m => ?_⟩
      have := h.2 w m
      rw [Bool.and_eq_true, Nat.ble_eq] at this
      exact this
  obtain ⟨nd, each⟩ := facts
  have long : (s.entries f e).length ≤ 1022 := by
    refine le_trans (le_of_eq ?_) short
    rw [entries]
    generalize Nat.shiftRight _ _ = x
    generalize Nat.land _ _ = n
    induction n generalizing x with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ (ih _)
  let l := (s.entries f e).map fun w => (Nat.land w 1023, 1)
  have page : s.markPage f e = packed 10 l := by
    rw [markPage, add_eq, packed, List.map_map]
    rfl
  have total : (l.map Prod.snd).sum ≤ 1022 := by
    rw [List.map_map, show (Prod.snd ∘ fun w => (Nat.land w 1023, 1)) = fun _ : ℕ => 1 from rfl, List.map_const']
    simpa using long
  have val : s.marked f e d = ProductRows.tally l d := by
    rw [marked, page, field_eq]
    exact field_packed (fun i => (tally_le_total l i).trans_lt (total.trans_lt (by decide))) d
  have cnt : ProductRows.tally l d = ((s.entries f e).filter fun w => Nat.land w 1023 = d).length := by
    rw [ProductRows.tally, List.map_map]
    induction s.entries f e with
    | nil => rfl
    | cons w r ih =>
      rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
      by_cases c : Nat.land w 1023 = d
      · rw [ite_eq_left (decide_eq_true c), List.length_cons, Nat.add_comm]
        exact congrArg _ (ite_eq_left c)
      · rw [ite_eq_right (by simpa using c)]
        exact (congrArg (· + _) (ite_eq_right c)).trans (Nat.zero_add _)
  rw [val, cnt, ← List.toFinset_card_of_nodup (nd.filter _)]
  have ok (w : ℕ) (m : w ∈ ((s.entries f e).filter fun w => Nat.land w 1023 = d).toFinset) :
      w >>> 10 < 2 ^ size (s.forest f) ∧
        Eligible (s.forest f) e (bits (size (s.forest f)) (w >>> 10)) (s.forest d) := by
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at m
    obtain ⟨m, rfl⟩ := m
    obtain ⟨a, b⟩ := each w m
    obtain ⟨x, y⟩ := v.posts_ok 7 a (mass_le _)
    rw [v.parents_ok 7 hf (mass_le _)] at b
    exact fit_eligible (by rw [(v.read hf).1]; exact mass_le f) x y b
  refine Finset.card_le_card_of_forall_subsingleton
    (fun w c => c.1.val = bits (size (s.forest f)) (w >>> 10)) (fun w m => ?_) fun c _ w mw w' mw' => ?_
  · obtain ⟨_, y⟩ := ok w m
    exact ⟨⟨⟨_, bits_length _ _⟩, ⟨s.forest d, y⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · have high := bits_inj (ok w mw.1).1 (ok w' mw'.1).1 (mw.2.symm.trans mw'.2)
    have low (x : ℕ) (m : x ∈ ((s.entries f e).filter fun w => Nat.land w 1023 = d).toFinset) : x % 2 ^ 10 = d := by
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at m
      exact (Nat.and_two_pow_sub_one_eq_mod x 10).symm.trans m.2
    have p := low w mw.1
    have q := low w' mw'.1
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at high
    rw [← Nat.div_add_mod w (2 ^ 10), ← Nat.div_add_mod w' (2 ^ 10), high, p, q]

end Growth1324.Lower.ForestTable
