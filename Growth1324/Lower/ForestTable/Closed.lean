module

public import Growth1324.Lower.ForestTable.Closing

@[expose] public section

/-!
# All conditions of the claims

The claims for restarts, starts, aligned shapes and outputs, and then `Store.closed`: the tests imply
`Claims.Closed`, if the two forms for the inverses are small enough.
-/

namespace Growth1324.Lower.ForestTable
open TreeGaps ProductRows ProductRows.Table BlockRenewal TreeCoefficients TreeCoefficients.Form
open MaskedJoins (node children promote children_node Segment Inside discount)
open scoped Classical
noncomputable section
namespace Store
variable {s : Store} {n : ℕ} {T : Sheet n}

/-! ## Offers with two addresses -/

theorem coord_eq (t : s.Tested T) (j : Fin n) : 0 < field 10 s.list j ∧ field 10 s.list j < 626 ∧
    (s.coord j).val = s.forest (field 10 s.list j) ∧ s.code (s.coord j).val = field 10 s.list j := by
  have v := t.toCatalog
  have h := t.shapes j j.isLt
  simp only [coordinateTest, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨a, b, _⟩ := h
  have ne : s.forest (field 10 s.list j) ≠ [] := fun e => by
    have := (v.empty b).mp e
    omega
  have sz : size (s.forest (field 10 s.list j)) ≤ 7 := by rw [(v.read b).1]; exact mass_le _
  have e : (s.coord j).val = s.forest (field 10 s.list j) := by rw [coord, shape, dite_eq_left ⟨ne, sz⟩]
  exact ⟨a, b, e, v.code_eq b e.symm⟩

theorem address_eq (k r : ℕ) : address k r = spots (k % 16384) 0 + spots r 0 := spots_split _ _

theorem restart_ok (t : s.Tested T) (A H : Forest) : Offers (s.restartOffer (s.code A) (s.code H))
    (if A = [] then 0 else s.inverse') (times (if A = [] then pow 0 else s.claims.inverse.2)
      ((List.finRange n).flatMap fun j => times [(1, 0, [1 + j.val])] (s.claims.peel A H (s.coord j).val))) := by
  intro k r hr
  have inner : s.restartOffer (s.code A) (s.code H) k r ≤
      Form.count ((List.finRange n).flatMap fun j => times [(1, 0, [1 + j.val])] (s.claims.peel A H (s.coord j).val))
        (power k) (address k r) := by
    rw [restartOffer, inputOffer, pick_eq]
    split
    · next h =>
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, t.coordinates] at h
      let j : Fin n := ⟨spot k - 1, by omega⟩
      have e : 1 + j.val = spot k := by change 1 + (spot k - 1) = _; omega
      refine le_trans ?_ (count_member (fun j => times [(1, 0, [1 + j.val])] (s.claims.peel A H (s.coord j).val))
        (List.mem_finRange j))
      rw [e, address_eq, ← spot_eq, spots_pos (by omega), count_times _ _ _ (zero_add _).symm]
      have c := (coord_eq t j).2.2.2
      change _ ≤ (s.form (s.peel (s.code A) (s.code H) (s.code (s.coord j).val))).count _ _
      rw [c]
      exact amount_move _ k r hr
    · exact Nat.zero_le _
  refine inner.trans (le_of_eq ?_)
  by_cases a : A = []
  · rw [ite_eq_left a, ite_eq_left a, count_pow, sub_zero, show spots 0 0 = 0 from rfl, zero_add]
  · rw [ite_eq_right a, ite_eq_right a, spots_pos t.small.2.2]
    exact (count_times _ _ _ (zero_add _).symm).symm

theorem full_ok (t : s.Tested T) (i : Index Shapes) : Offers (s.fullOffer (s.code i.val)) 0
    (times (s.claims.start i) s.claims.inverse.1) := by
  intro k r hr
  have ne := t.small.2.1
  rw [show spots 0 0 = 0 from rfl, zero_add, address_eq, fullOffer, pick_eq, pick_eq]
  split
  · next h =>
    obtain rfl := Nat.eq_of_beq_eq_true h
    rw [add_comm, spots_pos ne]
    exact (amount_zero _ k).trans (le_of_eq (count_right _ _).symm)
  split
  · next h =>
    have h := Nat.eq_of_beq_eq_true h
    rw [spot_eq] at h
    rw [h, spots_pos ne]
    exact (amount_move _ k r hr).trans (le_of_eq (count_right _ _).symm)
  · exact Nat.zero_le _

theorem pair_ok {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (la : a < 16384) (lb : b < 16384) :
    Offers (pairOffer a b) 0 (times [(1, 0, [a])] [(1, 0, [b])]) := by
  intro k r _
  have one : (times [(1, 0, [a])] [(1, 0, [b])]).count 0 (spots a 0 + spots b 0) = 1 := by
    rw [spots_pos ha, spots_pos hb, count_times _ _ _ (zero_add _).symm, count_cons, ite_eq_left ⟨rfl, rfl⟩]
    rfl
  rw [show spots 0 0 = 0 from rfl, zero_add, address_eq, pairOffer, pick_eq]
  split
  · next h =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    have at' (x : ℕ) (lx : x < 16384) (e : k = Nat.add x (Nat.mul 16 unit)) : power k = 0 ∧ k % 16384 = x := by
      have e : k = x + 16 * 16384 := e
      unfold power
      omega
    rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · obtain ⟨p, q⟩ := at' a la e
      rw [p, q, one]
    · obtain ⟨p, q⟩ := at' b lb e
      rw [p, q, add_comm, one]
  · exact Nat.zero_le _

theorem match_pos {j i : ℕ} (h : s.match' j i ≠ 0) : j < 626 ∧ i < 626 ∧ s.match' j i < 16384 := by
  rw [match', pick_eq] at h ⊢
  split at h
  · next c =>
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at c
    rw [ite_eq_left (by rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact c)]
    exact ⟨c.1, c.2, field_lt 14 _ _⟩
  · exact (h rfl).elim

theorem aligned_nil : s.aligned' [] [] = pow 0 := ite_eq_left (And.intro rfl rfl)

theorem aligned_eq {J I : Forest} (h : ¬ (J = [] ∧ I = [])) :
    s.aligned' J I = single (s.match' (s.code J) (s.code I)) := ite_eq_right h

theorem cell_eq {d a : Tree} {l : ℕ} (e : s.letter (s.code (children d)) (s.code (children a)) = l + 1) :
    s.claims.cellForm (n := n) d a = [(1, 0, [1 + n + l])] := by
  have c : s.cell d a = some l := by rw [cell, e]
  change (match s.cell d a with | some i => [(1, 0, [1 + n + i])] | none => [] : Form) = _
  rw [c]

theorem out_ok (t : s.Tested T) (j : Fin n) : Offers (s.outOffer (field 10 s.list j)) 0
    (s.claims.starts.toList.flatMap fun I => times (s.claims.aligned (s.coord j).val I.val) (s.claims.full I)) := by
  have v := t.toCatalog
  intro k r hr
  rw [show spots 0 0 = 0 from rfl, zero_add, address_eq, outOffer, pick_eq]
  split
  · next h =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨lo, pos, eq⟩ := h
    have ne : s.match' (field 10 s.list j) (r - s.origin) ≠ 0 := by
      have : spot k = s.match' (field 10 s.list j) (r - s.origin) := eq
      omega
    obtain ⟨_, hi, _⟩ := match_pos ne
    have nil : s.forest (r - s.origin) ≠ [] := fun e => by
      have := (v.empty hi).mp e
      omega
    have sz : size (s.forest (r - s.origin)) ≤ 7 := by rw [(v.read hi).1]; exact mass_le _
    let I : Index Shapes := ⟨s.forest (r - s.origin), nil, sz, trivial⟩
    have c : s.code I.val = r - s.origin := (v.read hi).2
    refine le_trans ?_ (count_member
      (fun I => times (s.claims.aligned (s.coord j).val I.val) (s.claims.full I)) (i := I) (by simp [claims]))
    have al : s.claims.aligned (s.coord j).val I.val = [(1, 0, [spot k])] := by
      refine (aligned_eq (J := (s.coord j).val) (I := I.val) fun h => nil h.2).trans ?_
      rw [(coord_eq t j).2.2.2, c, single, ite_eq_right ne]
      exact congrArg (fun x => [(1, 0, [x])]) eq.symm
    rw [al, ← spot_eq, spots_pos (by omega), count_times _ _ _ (zero_add _).symm]
    change _ ≤ (s.form (s.full (s.code I.val))).count _ _
    rw [c]
    exact amount_move _ k r hr
  · exact Nat.zero_le _

/-! ## Which claims exist -/

theorem form_zero (t : s.Tested T) : s.form 0 = [] := by
  have h := t.dead
  simp only [deadTest, Bool.and_eq_true, Nat.beq_eq] at h
  rw [form, monomials, h.1]
  rfl

theorem none_ok {g : Form} : Reach T [] g := .inl fun _ _ => Nat.zero_le _

theorem slot_eq (a h : ℕ) : s.slot a h = if h < field 10 s.bounds a then field 12 s.slots a + h else 2055 := by
  rw [slot, cond_eq_ite]
  exact if_congr (Nat.ble_eq.to_iff) rfl rfl

theorem page (t : s.Tested T) (a h : ℕ) : s.slot a h = 2055 ∨ a < 626 ∧ h < 626 ∧ mass a + mass h ≤ 7 ∧
    s.pairTest a h = true := by
  by_cases lt : h < field 10 s.bounds a
  · obtain ⟨x, y, z⟩ := t.toCatalog.bounded lt
    exact .inr ⟨x, y, z, t.pairs a x h lt⟩
  · exact .inl (by rw [slot_eq, ite_eq_right lt])

theorem field_zero (w i : ℕ) : field w 0 i = 0 := by rw [field_eq, Nat.zero_shiftRight, Nat.zero_mod]

theorem rest_exists (t : s.Tested T) {p : Bool} {a h i : ℕ} (ne : s.rest p a h i ≠ 0) :
    a < 626 ∧ h < 626 ∧ i < 626 ∧ s.reach (alone (s.restOffer p a h i)) 0 (s.rest p a h i) = true := by
  rcases page t a h with d | ⟨x, y, _, test⟩
  · have dead := t.dead
    simp only [deadTest, Bool.and_eq_true, Nat.beq_eq] at dead
    refine (ne ?_).elim
    cases p
    · change field 15 (s.rests.get (s.slot a h)) i = 0
      rw [d, dead.2.1, field_zero]
    · change field 15 (s.rests'.get (s.slot a h)) i = 0
      rw [d, dead.2.2.1, field_zero]
  · simp only [pairTest, Bool.and_eq_true] at test
    have r : i < 197 ∧ s.restTest p a h i = true := by
      cases p
      · exact page_ok test.1 ne
      · exact page_ok test.2.1 ne
    exact ⟨x, y, by omega, rec_true r.2 ne⟩

theorem peel_exists (t : s.Tested T) {a h i : ℕ} (ne : s.peel a h i ≠ 0) : a < 626 ∧ h < 626 ∧ mass a + mass h ≤ 7 ∧
    0 < i ∧ i < 626 ∧ s.reach (alone (s.peelOffer a h i)) 0 (s.peel a h i) = true := by
  rcases page t a h with d | ⟨x, y, z, test⟩
  · have dead := t.dead
    simp only [deadTest, Bool.and_eq_true, Nat.beq_eq] at dead
    refine (ne ?_).elim
    rw [peel, d, dead.2.2.2.1, field_zero]
  · simp only [pairTest, Bool.and_eq_true] at test
    obtain ⟨lt, r⟩ := page_ok test.2.2.1 ne
    have h := rec_true r ne
    rw [Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨x, y, z, h.1, lt, h.2⟩

theorem restart_exists (t : s.Tested T) {a h : ℕ} (ne : s.restart a h ≠ 0) : a < 626 ∧ h < 626 ∧
    s.reach (s.restartOffer a h) (pick (Nat.beq a 0) 0 s.inverse') (s.restart a h) = true := by
  rcases page t a h with d | ⟨x, y, _, test⟩
  · have dead := t.dead
    simp only [deadTest, Bool.and_eq_true, Nat.beq_eq] at dead
    refine (ne ?_).elim
    rw [restart, d]
    exact dead.2.2.2.2
  · simp only [pairTest, Bool.and_eq_true] at test
    exact ⟨x, y, rec_true test.2.2.2 ne⟩

/-! ## The conditions -/

theorem reach_rest (t : s.Tested T) (A H S : Forest) (p : Bool) : Reach T (s.claims.rest A H S p)
    (s.claims.base A H S p ++ Claims.guarded A S (s.claims.close A H S)) := by
  change Reach T (s.form (s.rest p (s.code A) (s.code H) (s.code S))) _
  by_cases ne : s.rest p (s.code A) (s.code H) (s.code S) = 0
  · rw [ne, form_zero t]; exact none_ok
  · obtain ⟨a, h, i, r⟩ := rest_exists t ne
    exact reach_ok t.toRows (rest_ok t.toCatalog a h i p) r

theorem reach_peel (t : s.Tested T) (A H : Forest) (b : Tree) (S : Forest) : Reach T (s.claims.peel A H (b :: S))
    (times (pow (if A = [] then 0 else 1))
      ((if [] = children b then s.claims.base A H S true ++ Claims.guarded A S (s.claims.peel A H S) else []) ++
        (s.claims.shifts A H (children b)).toList.flatMap fun d => s.claims.rest d.val.active d.val.tail S true)) := by
  change Reach T (s.form (s.peel (s.code A) (s.code H) (s.code (b :: S)))) _
  by_cases ne : s.peel (s.code A) (s.code H) (s.code (b :: S)) = 0
  · rw [ne, form_zero t]; exact none_ok
  · obtain ⟨a, h, le, _, i, r⟩ := peel_exists t ne
    have v := t.toCatalog
    have sz := v.size_pair a h le
    rw [(v.of_code a).2, (v.of_code h).2] at sz
    exact reach_ok t.toRows (peel_ok t a h sz i) r

theorem reach_restart (t : s.Tested T) (A H : Forest) : Reach T (s.claims.restart A H)
    (times (if A = [] then pow 0 else s.claims.inverse.2)
      ((List.finRange n).flatMap fun j => times [(1, 0, [1 + j.val])] (s.claims.peel A H (s.coord j).val))) := by
  change Reach T (s.form (s.restart (s.code A) (s.code H))) _
  by_cases ne : s.restart (s.code A) (s.code H) = 0
  · rw [ne, form_zero t]; exact none_ok
  · obtain ⟨a, _, r⟩ := restart_exists t ne
    have f : pick (Nat.beq (s.code A) 0) 0 s.inverse' = if A = [] then 0 else s.inverse' := by
      rw [pick_eq]
      exact if_congr (by rw [Nat.beq_eq, t.toCatalog.zero_iff a]) rfl rfl
    rw [f] at r
    exact reach_ok t.toRows (restart_ok t A H) r

theorem enter_ok (v : s.Catalog) {D : Forest} (lt : s.code D < 626) (ne : D ≠ []) (m k : ℕ) :
    s.amount (Nat.mul m unit) (Nat.add k unit) (s.rest false (s.hd (s.code D)) (s.tl (s.code D)) 0) ≤
      (s.claims.opening [] D [] false).count (power k - m) (address k 0) := by
  cases D with
  | nil => exact (ne rfl).elim
  | cons a F =>
    obtain ⟨_, x, y⟩ := v.view_cons lt
    rw [← x, ← y, Claims.opening, count_pow]
    have := amount_ok (s := s) (s.rest false (s.code (children a)) (s.code F) 0) k m 1 rfl
      (show Nat.add k unit = k + 1 * 16384 by rw [one_mul]; rfl)
    refine this.trans (le_of_eq ?_)
    change _ = (s.form (s.rest false (s.code (children a)) (s.code F) (s.code []))).count _ _
    rw [code_nil]
    exact congrArg (fun z => Form.count _ z _) (by push_cast; ring)

theorem restart_first (D : Forest) (m k : ℕ) : s.amount (Nat.mul m unit) k (s.restart 0 (s.code D)) ≤
    (s.claims.close [] D []).count (power k - m) (address k 0) := by
  rw [Claims.close, count_append, Claims.back, ite_eq_left rfl, count_pow]
  refine le_trans ?_ (Nat.le_add_left _ _)
  change _ ≤ (s.form (s.restart (s.code []) (s.code D))).count _ _
  rw [code_nil]
  refine (amount_ok _ k m 0 rfl (by omega)).trans (le_of_eq ?_)
  exact congrArg (fun z => Form.count _ z _) (by push_cast; ring)

theorem reach_start (t : s.Tested T) (i : Index Shapes) : Reach T (s.claims.start i) (times (pow i.val.length)
    (s.claims.opening [] i.val [] false ++ s.claims.close [] i.val [])) := by
  have v := t.toCatalog
  have lt := (v.write i.val i.property.2.1).1
  have test := t.starts _ lt
  rw [startTest, Bool.and_eq_true] at test
  change Reach T (s.form (s.first' (s.code i.val))) _
  by_cases ne : s.first' (s.code i.val) = 0
  · rw [ne, form_zero t]; exact none_ok
  refine reach_ok t.toRows (Offers.alone fun k => ?_) (rec_true test.1 ne)
  rw [count_pow, count_append, startOffer, ← (v.length_le lt).1]
  exact Nat.add_le_add (enter_ok v lt i.property.1 _ k) (restart_first _ _ k)

theorem reach_full (t : s.Tested T) (i : Index Shapes) :
    Reach T (s.claims.full i) (times (s.claims.start i) s.claims.inverse.1) := by
  have test := t.starts _ (t.toCatalog.write i.val i.property.2.1).1
  rw [startTest, Bool.and_eq_true] at test
  change Reach T (s.form (s.full (s.code i.val))) _
  by_cases ne : s.full (s.code i.val) = 0
  · rw [ne, form_zero t]; exact none_ok
  · exact reach_ok t.toRows (full_ok t i) (rec_true test.2 ne)

theorem match_test (t : s.Tested T) {j i : ℕ} (ne : s.match' j i ≠ 0) : s.len j = s.len i ∧
    0 < s.letter (s.hd j) (s.hd i) ∧ (if s.tl j + s.tl i = 0 then
      s.match' j i = s.coordinates + s.letter (s.hd j) (s.hd i) else 0 < s.match' (s.tl j) (s.tl i) ∧
        s.rowReach (pairOffer (s.coordinates + s.letter (s.hd j) (s.hd i)) (s.match' (s.tl j) (s.tl i)))
          0 (s.match' j i) 16 = true) := by
  have a := (match_pos ne).1
  have page : field 14 (s.aligned.get j) i ≠ 0 := fun z => ne (by rw [match', z]; cases and _ _ <;> rfl)
  have h := rec_true (page_ok (t.matches' j a) page).2 ne
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  refine ⟨h.1, h.2.1, ?_⟩
  have r := h.2.2
  split
  · next z =>
    rw [show Nat.beq (Nat.add (s.tl j) (s.tl i)) 0 = true from Nat.beq_eq.mpr z] at r
    exact Nat.eq_of_beq_eq_true r
  · next z =>
    rw [show Nat.beq (Nat.add (s.tl j) (s.tl i)) 0 = false from Bool.eq_false_iff.mpr fun e => z (Nat.beq_eq.mp e)] at r
    have r : (Nat.ble 1 _ && _) = true := r
    rw [Bool.and_eq_true, Nat.ble_eq] at r
    exact r

theorem reach_aligned (t : s.Tested T) (d : Tree) (J : Forest) (a : Tree) (I : Forest) :
    Reach T (s.claims.aligned (d :: J) (a :: I))
      (times (s.claims.cellForm (n := n) d a) (s.claims.aligned J I)) := by
  have v := t.toCatalog
  change Reach T (s.aligned' (d :: J) (a :: I)) (times (s.claims.cellForm (n := n) d a) (s.aligned' J I))
  rw [aligned_eq fun h => List.cons_ne_nil _ _ h.1, single]
  split
  · exact none_ok
  next ne =>
  obtain ⟨lj, li, lt⟩ := match_pos ne
  obtain ⟨_, pos, core⟩ := match_test t ne
  obtain ⟨pj, x, y⟩ := v.view_cons lj
  obtain ⟨pi, x', y'⟩ := v.view_cons li
  have tj : s.code J < 626 := by have := (v.parts pj lj).2.1; omega
  have ti : s.code I < 626 := by have := (v.parts pi li).2.1; omega
  rw [← x, ← x', ← y, ← y'] at core
  rw [← x, ← x'] at pos
  have cell : s.claims.cellForm (n := n) d a =
      [(1, 0, [s.coordinates + s.letter (s.code (children d)) (s.code (children a))])] := by
    obtain ⟨l, e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [cell_eq e, e, t.coordinates]
    rw [show 1 + n + l = n + l.succ by omega]
  have small : s.coordinates + s.letter (s.code (children d)) (s.code (children a)) < 16384 := by
    have : s.letter (s.code (children d)) (s.code (children a)) < 1024 := by
      rw [letter, pick_eq]
      split
      · exact field_lt 10 _ _
      · decide
    have := t.small.1
    have := t.coordinates
    omega
  rw [cell]
  split at core
  · next z =>
    have nj := (v.zero_iff tj).mp (by omega)
    have ni := (v.zero_iff ti).mp (by omega)
    subst nj ni
    rw [aligned_nil, core]
    refine .inl fun e z => le_of_eq ?_
    rfl
  · next z =>
    have no : ¬ (J = [] ∧ I = []) := fun h => z (by rw [(v.zero_iff tj).mpr h.1, (v.zero_iff ti).mpr h.2])
    rw [aligned_eq no, single,
      ite_eq_right core.1.ne']
    exact (row_ok t.toRows (pair_ok (by omega) core.1.ne' small (match_pos core.1.ne').2.2) core.2).2

/-- `Closing` defines `Store.Tested`. In `Closed`, `Store.closed` derives `Claims.Closed` from the tests and the two
inverse bounds for every `v` satisfying `Inside` and every solution of the corresponding rows. -/
theorem closed (t : s.Tested T) (h : ℝ) (inv : ∀ v : Index Shapes → ℝ, Inside v → ∀ y, T.Values h (v ∘ s.coord) y →
    y s.inverse ≤ (1 - U v)⁻¹ ∧ y s.inverse' ≤ (1 - discount h v)⁻¹) :
    s.claims.Closed (RoundedParents.reading floorSeven ∅) s.coord h T where
  child A H D d m := (Finset.mem_filter.mp m).2
  rest := reach_rest t
  nil A H := by
    change s.form (s.peel (s.code A) (s.code H) (s.code [])) = []
    by_cases ne : s.peel (s.code A) (s.code H) (s.code []) = 0
    · rw [ne, form_zero t]
    · have := (peel_exists t ne).2.2.2.1
      rw [code_nil] at this
      omega
  peel := reach_peel t
  restart A H := by
    rw [show (RoundedParents.reading floorSeven ∅).forest = fun I => I from
      funext (RoundedParents.forest_id floorSeven ∅)]
    exact reach_restart t A H
  start i := by
    rw [show (RoundedParents.reading floorSeven ∅).forest = fun I => I from
      funext (RoundedParents.forest_id floorSeven ∅)]
    exact reach_start t i
  full := reach_full t
  alignedNil := aligned_nil (s := s)
  aligned := reach_aligned t
  unequal J I ne := by
    refine (aligned_eq (J := J) (I := I) (by rintro ⟨rfl, rfl⟩; exact ne rfl)).trans ?_
    rw [single]
    split
    · rfl
    · next z =>
      obtain ⟨a, b, _⟩ := match_pos z
      have v := t.toCatalog
      have := (match_test t z).1
      rw [← (v.length_le a).1, ← (v.length_le b).1] at this
      exact (ne this).elim
  inverse v hv y hy := by
    obtain ⟨a, b⟩ := inv v hv y hy
    have one (i : ℕ) : Form.value h y [(1, 0, [i])] = y i := by simp [value_one]
    exact ⟨(one _).trans_le a, (one _).trans_le b⟩
  output j := by
    have test := t.shapes j j.isLt
    rw [coordinateTest, Bool.and_eq_true, Bool.and_eq_true] at test
    rw [t.out j]
    exact (row_ok t.toRows (out_ok t j) test.2.2).2

end Store
end
end Growth1324.Lower.ForestTable
