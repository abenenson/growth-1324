module

public import Growth1324.Lower.ForestTable.Offers
public import Growth1324.Lower.RoundedParents.Library

@[expose] public section

/-!
# The claims are closed

`Store.claims` gives the claims as functions of forests. The forms come from the tables, and a forest with more than
seven vertices has no claim.
`Closing` defines `Store.Tested`. In `Closed`, `Store.closed` derives `Claims.Closed` from the tests and the two
inverse bounds for every `v` satisfying `Inside` and every solution of the corresponding rows.
-/

namespace Growth1324.Lower.ForestTable
open TreeGaps ProductRows ProductRows.Table BlockRenewal TreeCoefficients TreeCoefficients.Form
open MaskedJoins (node children promote children_node Segment)
open scoped Classical
noncomputable section

theorem floorSeven : 2 ≤ 7 := by decide

/-- The shapes with at most seven vertices. -/
abbrev Shapes : Library := RoundedParents.trees floorSeven ∅

instance : Finite (Index Shapes) := RoundedParents.index_finite floorSeven ∅

/-- One address, if it is not zero. -/
def single (v : ℕ) : Form := if v = 0 then [] else [(1, 0, [v])]

namespace Store
variable (s : Store)

/-- The shape with the number i. -/
def shape (i : ℕ) : Index Shapes :=
  if h : s.forest i ≠ [] ∧ size (s.forest i) ≤ 7 then ⟨s.forest i, h.1, h.2, trivial⟩
  else ⟨[node []], List.cons_ne_nil _ _, by decide +kernel, trivial⟩

/-- The list of the coordinates. -/
def coord {n : ℕ} (j : Fin n) : Index Shapes := s.shape (field 10 s.list j)

def aligned' (J I : Forest) : Form := if J = [] ∧ I = [] then pow 0 else single (s.match' (s.code J) (s.code I))

/-- The number of the constant for two letters. -/
def cell (d a : Tree) : Option ℕ :=
  match s.letter (s.code (children d)) (s.code (children a)) with
  | 0 => none
  | l + 1 => some l

def claims : Claims Shapes where
  rest A H S p := s.form (s.rest p (s.code A) (s.code H) (s.code S))
  peel A H S := s.form (s.peel (s.code A) (s.code H) (s.code S))
  restart A H := s.form (s.restart (s.code A) (s.code H))
  start i := s.form (s.first' (s.code i.val))
  full i := s.form (s.full (s.code i.val))
  aligned := s.aligned'
  cell := s.cell
  inverse := ([(1, 0, [s.inverse])], [(1, 0, [s.inverse'])])
  shifts _ _ D := Finset.univ.filter fun d => d.val.child = D
  starts := (Set.toFinite Set.univ).toFinset

/-- All tests of the claims, for a sheet that has the rows of the tables. -/
structure Tested {n : ℕ} (T : Sheet n) : Prop extends s.Catalog, s.Rows T where
  marked : ∀ f < 626, ∀ e < 8, s.markTest counts f e = true
  dead : s.deadTest = true
  pairs : ∀ a < 626, ∀ h < field 10 s.bounds a, s.pairTest a h = true
  starts : ∀ i < 626, s.startTest i = true
  matches' : ∀ j < 626, s.matchPage j = true
  coordinates : s.coordinates = n
  small : n < 8192 ∧ s.inverse ≠ 0 ∧ s.inverse' ≠ 0
  shapes : ∀ j < n, s.coordinateTest j = true
  out : ∀ j : Fin n, T.out j = (((field 24 s.outs j >>> 14 : ℕ) : ℤ) - 16, spot (field 24 s.outs j))

variable {s} {n : ℕ} {T : Sheet n}

theorem rec_true {m : ℕ} {b : Bool} (h : (Nat.rec true (fun _ _ => b) m : Bool) = true) (ne : m ≠ 0) : b = true := by
  cases m with
  | zero => exact (ne rfl).elim
  | succ => exact h

theorem Catalog.cases (v : s.Catalog) {D : Forest} (lt : s.code D < 626) : s.code D = 0 ∧ D = [] ∨
    0 < s.code D ∧ ∃ a F, D = a :: F ∧ s.code (children a) = s.hd (s.code D) ∧ s.code F = s.tl (s.code D) := by
  obtain ⟨_, e⟩ := v.of_code lt
  rcases Nat.eq_zero_or_pos (s.code D) with z | pos
  · exact .inl ⟨z, by rw [← e, z, forest_zero]⟩
  · obtain ⟨a, b, _⟩ := v.parts pos lt
    refine .inr ⟨pos, _, _, e.symm.trans (v.view pos lt), ?_, ?_⟩
    · rw [children_node]; exact (v.read (by omega)).2
    · exact (v.read (by omega)).2

theorem Catalog.view_cons (v : s.Catalog) {a : Tree} {F : Forest} (lt : s.code (a :: F) < 626) :
    0 < s.code (a :: F) ∧ s.code (children a) = s.hd (s.code (a :: F)) ∧ s.code F = s.tl (s.code (a :: F)) := by
  rcases v.cases lt with ⟨_, e⟩ | ⟨pos, _, _, e, x, y⟩
  · cases e
  · obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact ⟨pos, x, y⟩

theorem Catalog.zero_iff (v : s.Catalog) {D : Forest} (lt : s.code D < 626) : s.code D = 0 ↔ D = [] := by
  rcases v.cases lt with ⟨z, e⟩ | ⟨pos, _, _, e, _⟩
  · exact iff_of_true z e
  · exact iff_of_false pos.ne' (by rw [e]; exact List.cons_ne_nil _ _)

/-! ## One form in an offer -/

theorem amount_ok (c k : ℕ) {x k' : ℕ} (a b : ℕ) (hx : x = a * 16384) (hk : k' = k + b * 16384) :
    s.amount x k' c ≤ (s.form c).count (power k + b - a) (address k 0) := by
  subst hx hk
  rw [amount, add_eq, form, Form.count, List.map_map]
  refine List.sum_le_sum fun q _ => ?_
  rw [pick_eq]
  split
  · next h =>
    have h : q >>> 10 + a * 16384 = k + b * 16384 := Nat.eq_of_beq_eq_true h
    have e : power (q >>> 10) = power k + b - a := by unfold power; omega
    have m : (q >>> 10) % 16384 = k % 16384 := by omega
    rw [low, Function.comp_apply, monomial, ite_eq_left]
    exact ⟨e, by rw [address, spots_zero, m]⟩
  · exact Nat.zero_le _

theorem amount_zero (c k : ℕ) : s.amount 0 k c ≤ (s.form c).count (power k) (address k 0) := by
  simpa using amount_ok (s := s) c k 0 0 rfl rfl

/-- The key with another address. -/
theorem amount_move (c k r : ℕ) (h : r < 16384) :
    s.amount 0 (Nat.add (above k) r) c ≤ (s.form c).count (power k) (spots r 0) := by
  have e : Nat.add (above k) r = k / 16384 * 16384 + r := by
    change k - spot k + r = _
    rw [spot_eq]
    omega
  have := amount_zero (s := s) c (Nat.add (above k) r)
  rw [address, e] at this
  rw [e]
  have p : power (k / 16384 * 16384 + r) = power k := by unfold power; omega
  have q : (k / 16384 * 16384 + r) % 16384 = r := by omega
  rwa [p, q] at this

theorem base_ok (v : s.Catalog) {A H S : Forest} (ha : s.code A < 626) (hh : s.code H < 626) (hs : s.code S < 626)
    (p : Bool) (m k : ℕ) {x : ℕ} (hx : x = m * 16384) :
    s.baseOffer p (s.code A) (s.code H) (s.code S) x k ≤ (s.claims.base A H S p).count (power k - m) (address k 0) := by
  rcases v.cases ha with ⟨za, rfl⟩ | ⟨pa, a, A, rfl, _⟩
  · rcases v.cases hs with ⟨zs, rfl⟩ | ⟨ps, b, S, rfl, _⟩
    · rw [Claims.base, ite_eq_left (And.intro rfl rfl), za]
      change pick _ (pick _ 1 0) 0 ≤ _
      rw [pick_eq, pick_eq]
      split
      · next h =>
        have h := (v.zero_iff hh).mp (Nat.eq_of_beq_eq_true h)
        rw [ite_eq_left h]
        split
        · next e =>
          have e : 16 * 16384 + x = k := Nat.eq_of_beq_eq_true e
          rw [pow, count_cons, ite_eq_left]
          · exact Nat.le_add_right _ _
          · refine ⟨show (0 : ℤ) = _ from ?_, ?_⟩
            · unfold power; omega
            · rw [address, show k % 16384 = 0 by omega]; rfl
        · exact Nat.zero_le _
      · exact Nat.zero_le _
    · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero ps.ne'
      rw [Claims.base, ite_eq_right (by simp), za, ht]
      change pick _ 0 (s.amount x (k + 16384) (s.rest false (s.hd (s.code H)) (s.tl (s.code H)) (t + 1))) ≤ _
      rw [pick_eq]
      split
      · exact Nat.zero_le _
      · next h =>
        rcases v.cases hh with ⟨z, _⟩ | ⟨ph, c, H, rfl, x', y'⟩
        · rw [z] at h; exact (h rfl).elim
        · rw [← x', ← y', show t + 1 = s.code (b :: S) from ht.symm, Claims.opening, count_pow]
          refine (amount_ok _ k m 1 hx (by omega)).trans (le_of_eq ?_)
          exact congrArg (fun z => Form.count _ z _) (by push_cast; ring)
  · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero pa.ne'
    rw [Claims.base, ite_eq_right (by simp)]
    have e : s.baseOffer p (s.code (a :: A)) (s.code H) (s.code S) x k =
        if p then s.amount x k (s.rest false (s.promoted (s.code (a :: A))) (s.code H) (s.code S)) else 0 := by
      rw [ht]; cases p <;> rfl
    rw [e]
    cases p with
    | false => exact Nat.zero_le _
    | true =>
      have c := (v.promoted_ok pa ha).2
      rw [(v.of_code ha).2] at c
      rw [ite_eq_left rfl, ← c]
      refine (amount_ok _ k m 0 hx (by omega)).trans (le_of_eq ?_)
      exact congrArg (fun z => Form.count _ z _) (by push_cast; ring)

theorem back_ok (v : s.Catalog) {A H S : Forest} (ha : s.code A < 626) (hs : s.code S < 626) (k : ℕ) :
    s.backOffer (s.code A) (s.code H) (s.code S) 0 k ≤
      (times (Claims.back A S) (s.claims.restart A H)).count (power k) (address k 0) := by
  rcases v.cases hs with ⟨zs, rfl⟩ | ⟨ps, _, _, eq, _⟩
  · rw [zs, Claims.back, ite_eq_left rfl, count_pow, sub_zero]
    exact amount_zero _ k
  · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero ps.ne'
    have e : s.backOffer (s.code A) (s.code H) (s.code S) 0 k = if Nat.beq (s.code A) 0 then 0 else
        if Nat.beq (field 3 s.flats (s.code S)) 0 then 0 else
          s.amount (0 + field 3 s.flats (s.code S) * 16384) k (s.restart (s.code A) (s.code H)) := by
      rw [← pick_eq, ← pick_eq, ht]; rfl
    rw [e]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    next na nf =>
      have f := v.flat hs (by simpa using nf)
      rw [(v.of_code hs).2] at f
      set m := field 3 s.flats (s.code S)
      have a : A ≠ [] := fun h => na (by rw [(v.zero_iff ha).mpr h]; rfl)
      have all : ∀ a ∈ S, children a = [] := fun a m => by
        rw [f] at m
        rw [List.eq_of_mem_replicate m, children_node]
      have len : S.length = m := by rw [f, List.length_replicate]
      rw [Claims.back, ite_eq_right (by rw [eq]; exact List.cons_ne_nil _ _), ite_eq_left ⟨a, all⟩, count_pow, len]
      refine (amount_ok _ k m 0 (Nat.zero_add _) (by omega)).trans (le_of_eq ?_)
      exact congrArg (fun z => Form.count _ z _) (by push_cast; ring)

theorem unless_ok (v : s.Catalog) {A S : Forest} (ha : s.code A < 626) (hs : s.code S < 626) {x : ℕ} {f : Form}
    {e : ℤ} {z : Multiset ℕ} (h : x ≤ f.count e z) :
    unlessEmpty (s.code A) (s.code S) x ≤ (Claims.guarded A S f).count e z := by
  rw [unlessEmpty, pick_eq, Claims.guarded]
  split
  · exact Nat.zero_le _
  · next no =>
    rw [ite_eq_right]
    · exact h
    · rintro ⟨a, b⟩
      exact no (by rw [(v.zero_iff ha).mpr a, (v.zero_iff hs).mpr b]; rfl)

theorem rest_ok (v : s.Catalog) {A H S : Forest} (ha : s.code A < 626) (hh : s.code H < 626) (hs : s.code S < 626)
    (p : Bool) : Offers (alone (s.restOffer p (s.code A) (s.code H) (s.code S))) 0
      (s.claims.base A H S p ++ Claims.guarded A S (s.claims.close A H S)) := by
  refine Offers.alone fun k => ?_
  rw [count_append]
  refine Nat.add_le_add ?_ (unless_ok v ha hs ?_)
  · simpa using base_ok v ha hh hs p 0 k rfl
  · rw [Claims.close, count_append]
    exact Nat.add_le_add (amount_zero _ k) (back_ok v ha hs k)

/-! ## The moves -/

theorem Catalog.length_le (v : s.Catalog) {D : Forest} (h : s.code D < 626) :
    D.length = s.len (s.code D) ∧ D.length ≤ size D := by
  refine ⟨by rw [v.len_eq h, (v.of_code h).2], ?_⟩
  clear h
  induction D with
  | nil => exact le_rfl
  | cons a D ih =>
    have := (tree_counts a).2.2
    rw [size_cons, List.length_cons]
    omega

theorem quota_eq (v : s.Catalog) {A H : Forest} (ha : s.code A < 626) {i : ℕ} (hi : i ≤ (A ++ H).length) :
    s.quota (s.code A) i = MaskedJoins.quota ((A ++ H).take i) A.length := by
  rw [quota, MaskedJoins.quota, List.length_take, Nat.min_eq_left hi, ← (v.length_le ha).1]
  simp only [pick_eq, Nat.beq_eq, Nat.ble_eq]
  split_ifs <;> omega

theorem move_ok (t : s.Tested T) {A H S D : Forest} (ha : s.code A < 626) (hh : s.code H < 626)
    (sz : size (A ++ H) ≤ 7) (hd : s.code D < 626) (m k : ℕ) {x : ℕ} (hx : x = m * 16384) :
    s.moveOffer (s.code A) (s.code H) (s.code D) (s.code S) x k ≤
      Form.count ((s.claims.shifts A H D).toList.flatMap fun d => s.claims.rest d.val.active d.val.tail S true)
        (power k - m) (address k 0) := by
  have v := t.toCatalog
  let F (i : ℕ) : ℕ := (s.claims.rest (A.drop i) (H.drop (i - A.length)) S true).count (power k - m) (address k 0)
  have lens : s.len (s.code A) + s.len (s.code H) = (A ++ H).length := by
    rw [← (v.length_le ha).1, ← (v.length_le hh).1, List.length_append]
  have total : (A ++ H).length ≤ 7 := by
    have := (v.length_le ha).2
    have := (v.length_le hh).2
    rw [size_append] at sz
    rw [List.length_append]
    omega
  have ea := (v.of_code ha).2
  have eh := (v.of_code hh).2
  have fit : mass (s.code A) + mass (s.code H) ≤ 7 := by
    rw [← (v.read ha).1, ← (v.read hh).1, ea, eh, ← size_append]
    exact sz
  have sum (n : ℕ) (f : ℕ → ℕ) : sumBelow n f = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; exact Nat.add_comm _ _
  have times (n c : ℕ) : (Nat.rec 0 (fun n _ => Nat.mul (Nat.succ n) c) n : ℕ) = n * c := by
    cases n with
    | zero => exact (Nat.zero_mul c).symm
    | succ => rfl
  rw [moveOffer, sum, count_flatMap]
  change _ ≤ ((s.claims.shifts A H D).toList.map fun d => F d.val.1.val).sum
  rw [Finset.sum_map_toList]
  have fiber (i : ℕ) (hi : i < (A ++ H).length) :
      s.marked (s.front (s.code A) (s.code H) (i + 1)) (s.quota (s.code A) (i + 1)) (s.code D) ≤
        ((s.claims.shifts A H D).filter fun d => d.val.1.val = i + 1).card := by
    obtain ⟨fl, fe⟩ := v.front_ok ha hh fit (i + 1)
    rw [ea, eh] at fe
    have q := quota_eq v (H := H) ha (Nat.succ_le_of_lt hi)
    have small : s.quota (s.code A) (i + 1) < 8 := by
      rw [q, MaskedJoins.quota, List.length_take]
      omega
    refine (v.marked_le fl (t.marked _ fl _ small) fe (v.of_code hd).2 hd).trans ?_
    rw [Nat.succ_eq_add_one] at q
    rw [q]
    refine Finset.card_le_card_of_injOn (fun c => ⟨⟨⟨i + 1, Nat.succ_lt_succ hi⟩, c⟩, fun e => ?_⟩) (fun c m => ?_)
      (fun c _ c' _ e => ?_)
    · exact Nat.succ_ne_zero i (congrArg (fun d : Segment A H => d.1.val) e)
    · rw [Finset.mem_coe, Finset.mem_filter] at m
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩, rfl⟩)
    · exact eq_of_heq (Sigma.mk.inj (Subtype.mk.inj e)).2
  have step (i : ℕ) (hi : i ∈ Finset.range (s.len (s.code A) + s.len (s.code H))) :
      (Nat.rec 0 (fun n _ => Nat.mul (Nat.succ n) (s.amount x k (s.rest true (s.active (s.code A) (Nat.succ i))
        (s.waiting (s.code A) (s.code H) (Nat.succ i)) (s.code S))))
        (s.marked (s.front (s.code A) (s.code H) (Nat.succ i)) (s.quota (s.code A) (Nat.succ i)) (s.code D)) : ℕ) ≤
      ∑ d ∈ (s.claims.shifts A H D).filter (fun d => d.val.1.val = i + 1), F d.val.1.val := by
    rw [Finset.mem_range, lens] at hi
    rw [times, Finset.sum_congr rfl fun d m => congrArg F (Finset.mem_filter.mp m).2, Finset.sum_const, smul_eq_mul]
    refine Nat.mul_le_mul (fiber i hi) ?_
    have a := (v.active_ok ha (i + 1)).2
    have b := (v.waiting_ok ha hh (i + 1)).2
    rw [ea] at a
    rw [ea, eh] at b
    rw [Nat.succ_eq_add_one, ← a, ← b]
    refine (amount_ok _ k m 0 hx (by omega)).trans (le_of_eq ?_)
    exact congrArg (fun z => Form.count _ z _) (by push_cast; ring)
  refine (Finset.sum_le_sum step).trans ?_
  rw [← Finset.sum_biUnion]
  · exact Finset.sum_le_sum_of_subset (Finset.biUnion_subset.mpr fun i _ => Finset.filter_subset _ _)
  · intro i _ j _ ne
    refine Finset.disjoint_left.mpr fun d m m' => ne ?_
    have a := (Finset.mem_filter.mp m).2
    have b := (Finset.mem_filter.mp m').2
    omega

theorem peel_ok (t : s.Tested T) {A H S : Forest} {b : Tree} (ha : s.code A < 626) (hh : s.code H < 626)
    (sz : size (A ++ H) ≤ 7) (hs : s.code (b :: S) < 626) :
    Offers (alone (s.peelOffer (s.code A) (s.code H) (s.code (b :: S)))) 0
      (times (pow (if A = [] then 0 else 1))
        ((if [] = children b then s.claims.base A H S true ++ Claims.guarded A S (s.claims.peel A H S) else []) ++
          (s.claims.shifts A H (children b)).toList.flatMap fun d => s.claims.rest d.val.active d.val.tail S true)) := by
  have v := t.toCatalog
  obtain ⟨pos, d, e⟩ := v.view_cons hs
  obtain ⟨hl, tl, _⟩ := v.parts pos hs
  refine Offers.alone fun k => ?_
  have x : pick (Nat.beq (s.code A) 0) 0 unit = (if A = [] then 0 else 1) * 16384 := by
    rw [pick_eq]
    simp only [Nat.beq_eq, v.zero_iff ha]
    split <;> rfl
  have z : (if A = [] then (0 : ℤ) else 1) = ((if A = [] then 0 else 1 : ℕ) : ℤ) := by split <;> rfl
  have ht : s.code S < 626 := by rw [e]; omega
  rw [count_pow, count_append, z, peelOffer, ← d, ← e]
  refine Nat.add_le_add ?_ (move_ok t ha hh sz (by rw [d]; omega) _ k x)
  rw [pick_eq]
  split
  · next h =>
    have h := (v.zero_iff (by rw [d]; omega)).mp (Nat.eq_of_beq_eq_true h)
    rw [ite_eq_left h.symm, count_append]
    refine Nat.add_le_add (base_ok v ha hh ht true _ k x) (unless_ok v ha ht ?_)
    refine (amount_ok _ k _ 0 x (by omega)).trans (le_of_eq ?_)
    exact congrArg (fun z => Form.count _ z _) (by push_cast; ring)
  · exact Nat.zero_le _

end Store
end
end Growth1324.Lower.ForestTable
