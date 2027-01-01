module

public import Growth1324.Lower.ForestTable.Forests
public import Growth1324.Lower.ForestTable.Marks
public import Growth1324.Lower.TreeCoefficients.Certificate

@[expose] public section

/-!
# The rules of the grid, by number

A rule is a word of 37 bits: the numbers of its forests, the cut and the two flags. `Store.ruleTest` computes the
result of a rule with the numbers of the forests. `Store.Catalog.rule_ok` proves that a rule with this test is one of
those that `Grid.Certified` may use.
-/

namespace Growth1324.Lower.ForestTable
open TreeGaps ProductRows ProductRows.Table TreeCoefficients
open MaskedJoins (node half_node)
open RoundedParents (reflect reflect_append reflect_nil reflect_twice)

theorem graft_tree (F G : Forest) : graft [node F] G = [node (graft F G)] := graft_node F G
theorem reflect_tree (F : Forest) : reflect [node F] = [node (reflect F)] := RoundedParents.reflect_node F

namespace Store
variable (s : Store)

/-- The rule of a word. -/
noncomputable def rule (w : ℕ) : Rule :=
  ⟨Nat.beq (flagX w) 1, Nat.beq (flagY w) 1, s.forest (ruleA w), s.forest (ruleD w),
    cut (s.forest (ruleP w)) (ruleCut w), s.forest (ruleR w)⟩

namespace Catalog
variable {s} (v : s.Catalog) {a d p r n e w : ℕ}
include v

theorem pair_view (_ : d < 626) (hp : p < 626) (le : mass d + 1 + mass p ≤ 7) :
    s.pair d p < 626 ∧ mass (s.pair d p) = mass d + 1 + mass p ∧
      s.forest (s.pair d p) = node (s.forest d) :: s.forest p := by
  obtain ⟨pos, lt, x, y, z⟩ := v.paired hp le
  refine ⟨lt, z, ?_⟩
  rw [v.view pos lt, x, y]

theorem graftLast_ok (n : ℕ) (ha : a < 626) (hp : p < 626) (b : mass a ≤ n) (le : mass a + mass p ≤ 7) :
    s.graftLast n a p < 626 ∧ mass (s.graftLast n a p) = mass a + mass p ∧
      s.forest (s.graftLast n a p) = graft (s.forest a) (s.forest p) := by
  induction n generalizing a with
  | zero =>
    have z : a = 0 := by unfold mass at b; split_ifs at b <;> omega
    subst a
    rw [forest_zero, graft_nil]
    exact ⟨hp, (Nat.zero_add _).symm, rfl⟩
  | succ n ih =>
    rcases Nat.eq_zero_or_pos a with rfl | pos
    · rw [forest_zero, graft_nil]
      exact ⟨hp, (Nat.zero_add _).symm, rfl⟩
    obtain ⟨h, t, sz, _⟩ := v.parts pos ha
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [v.view pos ha]
    rcases Nat.eq_zero_or_pos (s.tl a) with z | post
    · have e : s.graftLast (n + 1) a p = s.pair (s.graftLast n (s.hd a) p) 0 := by
        have : s.graftLast (n + 1) a p = Nat.rec (motive := fun _ => ℕ) p (fun _ _ =>
          Nat.rec (motive := fun _ => ℕ) (s.pair (s.graftLast n (s.hd a) p) 0)
            (fun _ _ => s.pair (s.hd a) (s.graftLast n (s.tl a) p)) (s.tl a)) a := rfl
        rw [this, z]
        generalize s.pair (s.graftLast n (s.hd a) p) 0 = q
        rw [hk]
        rfl
      rw [z, show mass 0 = 0 from rfl] at sz
      obtain ⟨x, y, u⟩ := ih (a := s.hd a) (by omega) (by omega) (by omega)
      obtain ⟨x', y', u'⟩ := v.pair_view x (by decide : 0 < 626) (by rw [show mass 0 = 0 from rfl]; omega)
      rw [e, z, u', u, y', y, forest_zero, graft_tree, show mass 0 = 0 from rfl]
      exact ⟨x', by omega, rfl⟩
    · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero post.ne'
      have e : s.graftLast (n + 1) a p = s.pair (s.hd a) (s.graftLast n (s.tl a) p) := by
        have : s.graftLast (n + 1) a p = Nat.rec (motive := fun _ => ℕ) p (fun _ _ =>
          Nat.rec (motive := fun _ => ℕ) (s.pair (s.graftLast n (s.hd a) p) 0)
            (fun _ _ => s.pair (s.hd a) (s.graftLast n (s.tl a) p)) (s.tl a)) a := rfl
        rw [this, hk']
        generalize s.pair (s.hd a) _ = q
        rw [hk]
      obtain ⟨x, y, u⟩ := ih (a := s.tl a) (by omega) (by omega) (by omega)
      obtain ⟨x', y', u'⟩ := v.pair_view (by omega : s.hd a < 626) x (by omega)
      have ne : s.forest (s.tl a) ≠ [] := fun h => post.ne' ((v.empty (by omega)).mp h)
      rw [e, u', u, y', y, graft_cons _ ne]
      exact ⟨x', by omega, rfl⟩

theorem graftFirst_ok (n : ℕ) (hr : r < 626) (hp : p < 626) (b : mass r ≤ n) (le : mass r + mass p ≤ 7) :
    s.graftFirst n r p < 626 ∧ mass (s.graftFirst n r p) = mass r + mass p ∧
      s.forest (s.graftFirst n r p) = reflect (graft (reflect (s.forest r)) (reflect (s.forest p))) := by
  have base : s.forest p = reflect (graft (reflect []) (reflect (s.forest p))) := by
    rw [reflect_nil, graft_nil, reflect_twice]
  induction n generalizing r with
  | zero =>
    have z : r = 0 := by unfold mass at b; split_ifs at b <;> omega
    subst r
    rw [forest_zero]
    exact ⟨hp, (Nat.zero_add _).symm, base⟩
  | succ n ih =>
    rcases Nat.eq_zero_or_pos r with rfl | pos
    · rw [forest_zero]
      exact ⟨hp, (Nat.zero_add _).symm, base⟩
    obtain ⟨h, t, sz, _⟩ := v.parts pos hr
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have e : s.graftFirst (n + 1) r p = s.pair (s.graftFirst n (s.hd r) p) (s.tl r) := by
      have : s.graftFirst (n + 1) r p = Nat.rec (motive := fun _ => ℕ) p (fun _ _ =>
        s.pair (s.graftFirst n (s.hd r) p) (s.tl r)) r := rfl
      rw [this]
      generalize s.pair _ _ = q
      rw [hk]
    obtain ⟨x, y, u⟩ := ih (r := s.hd r) (by omega) (by omega) (by omega)
    obtain ⟨x', y', u'⟩ := v.pair_view x (by omega : s.tl r < 626) (by omega)
    rw [e, u', u, y', y, v.view pos hr]
    refine ⟨x', by omega, ?_⟩
    rw [show node (s.forest (s.hd r)) :: s.forest (s.tl r) = [node (s.forest (s.hd r))] ++ s.forest (s.tl r) from rfl,
      reflect_append, reflect_tree, graft_append (List.cons_ne_nil _ _), graft_tree, reflect_append, reflect_tree,
      reflect_twice]
    rfl

theorem upTo_ok (ha : a < 626) (i : ℕ) : s.upTo a i < 626 ∧ s.forest (s.upTo a i) = (s.forest a).take i := by
  obtain ⟨ea, la⟩ := v.roots_ok 7 ha (mass_le a)
  have r := v.join_eq (l := (s.roots 7 a).take i) (D := (s.forest a).take i)
    (fun x m => la x (List.mem_of_mem_take m)) (by rw [List.map_take, ea])
    ((size_take _ _).trans ((v.read ha).1.trans_le (mass_le a)))
  exact ⟨r.1, r.2.1⟩

theorem from_ok (ha : a < 626) (i : ℕ) : s.active a i < 626 ∧ s.forest (s.active a i) = (s.forest a).drop i := by
  obtain ⟨lt, e⟩ := v.active_ok ha i
  refine ⟨lt, ?_⟩
  rw [← e]
  exact (v.of_code (by rw [e]; exact lt)).2

/-- A word that passes the test is an allowed rule. -/
theorem rule_ok (ha : a < 197) (h : s.ruleTest a d e w = true) :
    ruleA w < 197 ∧ ruleD w < 197 ∧ ruleP w < 626 ∧ ruleR w < 626 ∧ ruleCut w ≤ (s.forest (ruleP w)).length ∧
      Allowed (cut (s.forest a) e) (s.forest d) (s.rule w) := by
  have bit (x k : ℕ) : Nat.land (Nat.shiftRight x k) 1 = 0 ∨ Nat.land (Nat.shiftRight x k) 1 = 1 := by
    rw [show Nat.land (Nat.shiftRight x k) 1 = Nat.shiftRight x k % 2 from Nat.and_one_is_mod _]
    omega
  simp only [ruleTest, Bool.and_eq_true] at h
  obtain ⟨la, ld, lc, no, hx, hy⟩ := h
  have la : ruleA w < 197 := Nat.ble_eq.mp la
  have ld : ruleD w < 197 := Nat.ble_eq.mp ld
  have lc : ruleCut w ≤ s.len (ruleP w) := Nat.ble_eq.mp lc
  have ma := (small_iff _).mpr la
  have md := (small_iff _).mpr ld
  have zero : mass 0 = 0 := rfl
  -- the first forest with its cut
  have first : ruleP w < 626 ∧ (s.rule w).out = cut (s.forest a) e := by
    have parts (hp : ruleP w < 626) : mass (s.upTo (ruleP w) (ruleCut w)) + mass (s.active (ruleP w) (ruleCut w)) =
        mass (ruleP w) := by
      obtain ⟨x, y⟩ := v.upTo_ok hp (ruleCut w)
      obtain ⟨x', y'⟩ := v.from_ok hp (ruleCut w)
      rw [← (v.read x).1, ← (v.read x').1, ← (v.read hp).1, y, y', ← size_append, List.take_append_drop]
    rcases bit w 36 with b | b
    · have b : flagX w = 0 := b
      rw [b] at hx
      have hx : (Nat.ble _ _ && (Nat.beq _ _ && Nat.beq _ _)) = true := hx
      rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.beq_eq] at hx
      obtain ⟨le, x, y⟩ := hx
      obtain ⟨_, hp, m⟩ := v.bounded (Nat.lt_of_succ_le le)
      have sum := parts hp
      obtain ⟨_, _, g⟩ := v.graftLast_ok 7 (by omega : ruleA w < 626) (v.upTo_ok hp (ruleCut w)).1 (mass_le _) (by omega)
      refine ⟨hp, ?_⟩
      change nextX (Nat.beq (flagX w) 1) _ _ = _
      rw [b, nextX, ite_eq_right (by decide)]
      refine Prod.ext ?_ ?_
      · change graft (s.forest (ruleA w)) ((s.forest (ruleP w)).take (ruleCut w)) = (s.forest a).take e
        rw [← (v.upTo_ok hp _).2, ← g, x, (v.upTo_ok (by omega) _).2]
      · change (s.forest (ruleP w)).drop (ruleCut w) = (s.forest a).drop e
        rw [← (v.from_ok hp _).2, y, (v.from_ok (by omega) _).2]
    · have b : flagX w = 1 := b
      rw [b] at hx
      have hx : (Nat.ble _ _ && (Nat.beq _ _ && Nat.beq _ _)) = true := hx
      rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.beq_eq] at hx
      obtain ⟨le, rfl, y⟩ := hx
      obtain ⟨_, hp, m⟩ := v.bounded (Nat.lt_of_succ_le le)
      obtain ⟨_, mp, _⟩ := v.pair_view (by omega : ruleA w < 626) (by decide : 0 < 626) (by omega)
      have sum := parts hp
      obtain ⟨g1, g2, g⟩ := v.graftLast_ok 7 (by omega : ruleA w < 626) (v.upTo_ok hp (ruleCut w)).1 (mass_le _)
        (by omega)
      obtain ⟨_, _, u⟩ := v.pair_view g1 (v.from_ok hp (ruleCut w)).1 (by omega)
      refine ⟨hp, ?_⟩
      change nextX (Nat.beq (flagX w) 1) _ _ = _
      rw [b, nextX, ite_eq_left (by decide)]
      refine Prod.ext rfl ?_
      change graft [node (s.forest (ruleA w))] ((s.forest (ruleP w)).take (ruleCut w)) ++
        (s.forest (ruleP w)).drop (ruleCut w) = s.forest a
      rw [← y, u, g, graft_tree, (v.upTo_ok hp _).2, (v.from_ok hp _).2]
      rfl
  -- the second forest
  have second : ruleR w < 626 ∧ (s.rule w).dest = s.forest d := by
    rcases bit w 35 with b | b
    · have b : flagY w = 0 := b
      rw [b] at hy
      have hy : (Nat.ble _ _ && Nat.beq _ _) = true := hy
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hy
      obtain ⟨_, hr, m⟩ := v.bounded (Nat.lt_of_succ_le hy.1)
      refine ⟨hr, ?_⟩
      change nextY (Nat.beq (flagY w) 1) _ _ = _
      rw [b, nextY, ite_eq_right (by decide), ← hy.2]
      exact (v.graftFirst_ok 7 hr (by omega) (mass_le _) (by omega)).2.2.symm
    · have b : flagY w = 1 := b
      rw [b] at hy
      have hy : (Nat.ble _ _ && Nat.beq _ _) = true := hy
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hy
      obtain ⟨_, hr, m⟩ := v.bounded (Nat.lt_of_succ_le hy.1)
      obtain ⟨_, mp, _⟩ := v.pair_view (by omega : ruleD w < 626) (by decide : 0 < 626) (by omega)
      refine ⟨hr, ?_⟩
      change nextY (Nat.beq (flagY w) 1) _ _ = _
      rw [b, nextY, ite_eq_left (by decide), ← hy.2]
      exact (v.pair_view (by omega) hr (by omega)).2.2.symm
  rw [v.len_eq first.1] at lc
  refine ⟨la, ld, first.1, second.1, lc, first.2, second.2, fun bad => ?_, fun bad => ?_⟩
  · have x : Nat.beq (flagX w) 1 = false := congrArg Rule.x bad
    have y : Nat.beq (flagY w) 1 = false := congrArg Rule.y bad
    have p := (v.empty (by omega : ruleA w < 626)).mp (congrArg Rule.A bad)
    have q := (v.empty (by omega : ruleD w < 626)).mp (congrArg Rule.D bad)
    rw [x, y, p, q] at no
    cases no
  · have x : Nat.beq (flagX w) 1 = false := congrArg Rule.x bad
    have y : Nat.beq (flagY w) 1 = false := congrArg Rule.y bad
    have p := congrArg (fun i : Rule => i.P.1 ++ i.P.2) bad
    have p := (v.empty first.1).mp ((List.take_append_drop _ _).symm.trans p)
    have q := (v.empty second.1).mp (congrArg Rule.R bad)
    rw [x, y, p, q, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at no
    rcases no with h | h | h
    · cases h
    · cases h
    · cases h.2

/-- Different words are different rules. -/
theorem rule_inj {w' : ℕ} (lt : w < 2 ^ 37) (lt' : w' < 2 ^ 37)
    (h : ruleA w < 197 ∧ ruleD w < 197 ∧ ruleP w < 626 ∧ ruleR w < 626 ∧ ruleCut w ≤ (s.forest (ruleP w)).length)
    (h' : ruleA w' < 197 ∧ ruleD w' < 197 ∧ ruleP w' < 626 ∧ ruleR w' < 626 ∧
      ruleCut w' ≤ (s.forest (ruleP w')).length) (eq : s.rule w = s.rule w') : w = w' := by
  have num {i j : ℕ} (hi : i < 626) (hj : j < 626) (e : s.forest i = s.forest j) : i = j :=
    (v.read hi).2.symm.trans (v.code_eq hj e.symm)
  obtain ⟨a, d, p, r, c⟩ := h
  obtain ⟨a', d', p', r', c'⟩ := h'
  have ea := num (by omega) (by omega) (congrArg Rule.A eq)
  have ed := num (by omega) (by omega) (congrArg Rule.D eq)
  have er := num r r' (congrArg Rule.R eq)
  have ep := num p p' (by
    have := congrArg (fun i : Rule => i.P.1 ++ i.P.2) eq
    exact (List.take_append_drop _ _).symm.trans (this.trans (List.take_append_drop _ _)))
  have ec : ruleCut w = ruleCut w' := by
    have := congrArg (fun i : Rule => i.P.1.length) eq
    change ((s.forest _).take _).length = ((s.forest _).take _).length at this
    rwa [List.length_take, List.length_take, Nat.min_eq_left c, Nat.min_eq_left c'] at this
  have ex : Nat.beq (flagX w) 1 = Nat.beq (flagX w') 1 := congrArg Rule.x eq
  have ey : Nat.beq (flagY w) 1 = Nat.beq (flagY w') 1 := congrArg Rule.y eq
  have mod (x k : ℕ) : Nat.land x (2 ^ k - 1) = x % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod _ _
  have flag (x y : ℕ) (e : Nat.beq (Nat.land x (2 ^ 1 - 1)) 1 = Nat.beq (Nat.land y (2 ^ 1 - 1)) 1) : x % 2 = y % 2 := by
    rw [mod, mod] at e
    have e := Bool.eq_iff_iff.mp e
    rw [Nat.beq_eq, Nat.beq_eq] at e
    omega
  have fx := flag _ _ ex
  have fy := flag _ _ ey
  have ea : Nat.land _ (2 ^ 8 - 1) = Nat.land _ (2 ^ 8 - 1) := ea
  have ed : Nat.land _ (2 ^ 8 - 1) = Nat.land _ (2 ^ 8 - 1) := ed
  have er : Nat.land _ (2 ^ 8 - 1) = Nat.land _ (2 ^ 8 - 1) := er
  have ep : Nat.land _ (2 ^ 8 - 1) = Nat.land _ (2 ^ 8 - 1) := ep
  have ec : Nat.land _ (2 ^ 3 - 1) = Nat.land _ (2 ^ 3 - 1) := ec
  rw [mod, mod] at ea ed er ep ec
  simp only [show ∀ x y : ℕ, Nat.shiftRight x y = x >>> y from fun _ _ => rfl, Nat.shiftRight_eq_div_pow] at *
  omega

end Catalog
end Store
end Growth1324.Lower.ForestTable
