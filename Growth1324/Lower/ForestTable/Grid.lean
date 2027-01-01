module

public import Growth1324.Lower.ForestTable.Rules
public import Growth1324.Lower.TreeCoefficients.Sound
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# The grid

`Costs` has the values of the grid in units of 2 ^ (-44), and the rules for each pair of forests and each cut.
`Costs.certified` proves that every pair in the region is certified, if all pairs pass `Costs.pairTest`.
-/

namespace Growth1324.Lower.ForestTable
open TreeGaps ProductRows ProductRows.Table TreeCoefficients

/-- The price of a vertex. -/
def price : ℚ := 2967 / 10000

theorem wide_lt (n x : ℕ) : ∀ w ∈ wide n x, w < 2 ^ 37 := by
  induction n generalizing x with
  | zero => exact fun w m => (List.not_mem_nil m).elim
  | succ n ih => exact List.forall_mem_cons.mpr ⟨Nat.lt_succ_of_le Nat.and_le_right, ih _⟩

namespace Costs
variable (c : Costs) (s : Store)

/-- A value in the units of the table. -/
def unit (n : ℕ) : ℚ := (n : ℚ) / (2 : ℚ) ^ 44

open scoped Classical in
noncomputable def grid : Grid :=
  ⟨unit (c.z 0 0), fun A D => unit (c.z (s.code A) (s.code D)),
    fun P D => unit (c.v (s.code (P.1 ++ P.2)) P.1.length (s.code D))⟩

variable {c s} {a d e : ℕ}

theorem quotient_ok {root m v n : ℕ} (h : quotientTest root m v n = true) :
    divCheck (price ^ 2 * (n : ℚ) / ((2 : ℚ) ^ 44) ^ 2) (1 - (m : ℚ) * price ^ 2 * unit root) (unit v) = true := by
  rw [quotientTest, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  have den : (m : ℚ) * 8803089 * root < 100000000 * 2 ^ 44 := by exact_mod_cast h.1
  have cmp : (v : ℚ) * (100000000 * 2 ^ 44) ≤ 8803089 * n + v * (m * 8803089 * root) := by exact_mod_cast h.2
  rw [divCheck, decide_eq_true_eq]
  unfold unit price
  refine ⟨?_, by positivity, ?_⟩
  · have e : (1 : ℚ) - m * (2967 / 10000) ^ 2 * (root / 2 ^ 44) =
        (100000000 * 2 ^ 44 - m * 8803089 * root) / (100000000 * 2 ^ 44) := by field_simp; ring
    rw [e]
    exact div_pos (sub_pos.mpr den) (by positivity)
  · have e : (v : ℚ) / 2 ^ 44 * (1 - m * (2967 / 10000) ^ 2 * (root / 2 ^ 44)) =
        (v * (100000000 * 2 ^ 44) - v * (m * 8803089 * root)) / (100000000 * (2 ^ 44) ^ 2) := by field_simp; ring
    have f : (2967 / 10000 : ℚ) ^ 2 * n / (2 ^ 44) ^ 2 = 8803089 * n / (100000000 * (2 ^ 44) ^ 2) := by
      field_simp; ring
    rw [e, f]
    exact div_le_div_of_nonneg_right (by linarith only [cmp]) (by positivity)

theorem sum_scaled (l : List ℕ) (F : ℕ → ℚ) (f : ℕ → ℕ) (k : ℚ) (h : ∀ x ∈ l, F x = k * f x) :
    (l.map F).sum = k * ((l.map f).sum : ℕ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a, b⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, a, ih b, Nat.cast_add]
    ring

theorem sumBelow_eq (n : ℕ) (f : ℕ → ℕ) : sumBelow n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; exact Nat.add_comm _ _

open scoped Classical in
/-- The rules of a list of words. -/
noncomputable def ruleSet (s : Store) (l : List ℕ) : Finset Rule := (l.map s.rule).toFinset

theorem words_ok (w : s.Catalog) (ha : a < 197)
    (h : (List.rec true (fun x l _ => and (ascending l x) (every (s.ruleTest a d e) (x :: l))) (c.words a d e) : Bool) = true) :
    (∀ i ∈ ruleSet s (c.words a d e), Allowed (cut (s.forest a) e) (s.forest d) i) ∧
      (c.grid s).b price (ruleSet s (c.words a d e)) = price ^ 2 * (c.amount a d e : ℚ) / ((2 : ℚ) ^ 44) ^ 2 := by
  classical
  have facts : (c.words a d e).Nodup ∧ ∀ x ∈ c.words a d e, s.ruleTest a d e x = true := by
    cases l : c.words a d e with
    | nil => simp
    | cons x t =>
      rw [l] at h
      have h : (ascending t x && every _ (x :: t)) = true := h
      rw [Bool.and_eq_true, every_iff] at h
      exact ⟨((ascending_iff _ _).mp h.1).imp fun a => a.ne, h.2⟩
  obtain ⟨nd, each⟩ := facts
  have small : ∀ x ∈ c.words a d e, x < 2 ^ 37 := wide_lt _ _
  have nodup : ((c.words a d e).map s.rule).Nodup := by
    refine List.Nodup.map_on (fun x mx y my q => ?_) nd
    obtain ⟨a1, a2, a3, a4, a5, _⟩ := w.rule_ok ha (each x mx)
    obtain ⟨b1, b2, b3, b4, b5, _⟩ := w.rule_ok ha (each y my)
    exact w.rule_inj (small x mx) (small y my) ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ q
  constructor
  · intro i m
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    exact (w.rule_ok ha (each x mx)).2.2.2.2.2
  · unfold Grid.b ruleSet
    rw [List.sum_toFinset _ nodup, List.map_map, amount, add_eq]
    have step (x : ℕ) (mx : x ∈ c.words a d e) :
        price ^ 2 * ((c.grid s).z (s.rule x).A (s.rule x).D * (c.grid s).v (s.rule x).P (s.rule x).R) =
          price ^ 2 / ((2 : ℚ) ^ 44) ^ 2 *
            ((c.z (ruleA x) (ruleD x) * c.v (ruleP x) (ruleCut x) (ruleR x) : ℕ) : ℚ) := by
      obtain ⟨a1, a2, a3, a4, a5, _⟩ := w.rule_ok ha (each x mx)
      have e1 : s.code (s.forest (ruleA x)) = ruleA x := (w.read (by omega)).2
      have e2 : s.code (s.forest (ruleD x)) = ruleD x := (w.read (by omega)).2
      have e3 : s.code ((cut (s.forest (ruleP x)) (ruleCut x)).1 ++ (cut (s.forest (ruleP x)) (ruleCut x)).2) = ruleP x := by
        rw [recover]
        exact (w.read a3).2
      have e4 : s.code (s.forest (ruleR x)) = ruleR x := (w.read a4).2
      have e5 : (cut (s.forest (ruleP x)) (ruleCut x)).1.length = ruleCut x := by
        rw [cut, List.length_take, Nat.min_eq_left a5]
      simp only [grid, Store.rule]
      rw [e1, e2, e3, e4, e5, unit, unit, Nat.cast_mul]
      ring
    exact (sum_scaled _ _ _ _ step).trans (div_mul_eq_mul_div _ _ _)

/-- One step of the grid: a pair that passes its test is certified, if all smaller pairs are. -/
theorem step (w : s.Catalog) (ha : a < 197) (hd : d < 197) (h : c.pairTest s a d = true)
    (region : Region 7 8 (s.forest a) (s.forest d)) (pos : 0 < size (s.forest a) + size (s.forest d))
    (prev : ∀ A D, Region 7 8 A D → size A + size D < size (s.forest a) + size (s.forest d) →
      (c.grid s).Certified price 7 8 A D) : (c.grid s).Certified price 7 8 (s.forest a) (s.forest d) := by
  have ne : ¬ a + d = 0 := by
    intro z
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ d = 0 := by omega
    rw [Store.forest_zero] at pos
    exact Nat.lt_irrefl 0 pos
  have ca : s.code (s.forest a) = a := (w.read (by omega)).2
  have cd : s.code (s.forest d) = d := (w.read (by omega)).2
  have len : s.len a = (s.forest a).length := w.len_eq (by omega)
  rw [pairTest, Bool.or_eq_true, Bool.and_eq_true] at h
  have h := h.resolve_left fun z => ne (Nat.eq_of_beq_eq_true z)
  have cuts (e : ℕ) (he : e ≤ (s.forest a).length) := by
    have := below_iff.mp h.1 e (by rw [len]; exact Nat.lt_succ_of_le he)
    rw [cutTest, Bool.and_eq_true] at this
    exact this
  have valid (e : ℕ) (he : e ≤ (s.forest a).length) := words_ok w ha (cuts e he).1
  have zz : (c.grid s).z (s.forest a) (s.forest d) = unit (c.z a d) := by
    change unit (c.z (s.code _) (s.code _)) = _
    rw [ca, cd]
  refine Grid.Certified.step (fun e => ruleSet s (c.words a d e)) region pos (fun e he i hi => (valid e he).1 i hi)
    (fun e he i hi => ?_) (fun e he i hi => ?_) ?_ (fun e he => ?_)
  · obtain ⟨r, _, lt, _⟩ := region.closed ((valid e he).1 i hi)
    exact prev _ _ r lt
  · obtain ⟨_, r, _, lt⟩ := region.closed ((valid e he).1 i hi)
    exact prev _ _ r lt
  · have q := quotient_ok h.2
    rw [Nat.cast_ofNat, sumBelow_eq, len] at q
    rw [zz]
    convert q using 1
    rw [Finset.sum_congr rfl fun e he => (valid e (Nat.lt_succ_iff.mp (Finset.mem_range.mp he))).2, Nat.cast_sum,
      Finset.mul_sum, Finset.sum_div]
    rfl
  · have q := quotient_ok (cuts e he).2
    rw [Nat.cast_one, one_mul, pick_eq] at q
    have vv : (c.grid s).v (cut (s.forest a) e) (s.forest d) = unit (c.v a e d) := by
      change unit (c.v (s.code _) _ (s.code _)) = _
      rw [recover, ca, cd, cut, List.length_take, Nat.min_eq_left he]
    rw [zz, vv, (valid e he).2]
    refine Eq.trans ?_ q
    change divCheck (_ + if e = _ then price ^ 2 * unit (c.z 0 0) * unit (c.z a d) else 0) _ _ = _
    refine congrArg (fun n => divCheck n _ _) ?_
    by_cases x : e = (s.forest a).length
    · rw [ite_eq_left x, ite_eq_left (by rw [len]; exact Nat.beq_eq.mpr x)]
      unfold unit
      rw [show Nat.add (c.amount a d e) (Nat.mul (c.z 0 0) (c.z a d)) = c.amount a d e + c.z 0 0 * c.z a d from rfl]
      push_cast
      ring
    · rw [ite_eq_right x, ite_eq_right (by rw [len, Nat.beq_eq]; exact x), add_zero]
      rfl

/-- All pairs in the region are certified. -/
theorem certified (w : s.Catalog) (all : ∀ a < 197, ∀ d < reachOf a, c.pairTest s a d = true)
    (base : c.v 0 0 0 = c.z 0 0) (A D : Forest) (r : Region 7 8 A D) : (c.grid s).Certified price 7 8 A D := by
  suffices ∀ k A D, Region 7 8 A D → size A + size D < k → (c.grid s).Certified price 7 8 A D from
    this _ A D r (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro A D _ h; omega
  | succ k ih =>
    intro X Y reg lt
    by_cases pos : 0 < size X + size Y
    · obtain ⟨a1, a2, a3⟩ := reg
      have vx := w.write X (by omega)
      have vy := w.write Y (by omega)
      have bx := (small_iff _).mp (vx.2.1.trans_lt (by omega))
      have by' := (small_iff _).mp (vy.2.1.trans_lt (by omega))
      have t := all _ bx (s.code Y) (by
        rw [reachOf, fewer_iff _ _ (by omega), vx.2.1, vy.2.1]
        omega)
      have := step w bx by' t
      rw [vx.2.2, vy.2.2] at this
      exact this ⟨a1, a2, a3⟩ pos fun A D r l => ih A D r (by omega)
    · obtain rfl := RoundedParents.empty_of_size (show size X = 0 by omega)
      obtain rfl := RoundedParents.empty_of_size (show size Y = 0 by omega)
      refine .empty ?_ ?_
      · change unit (c.z (s.code []) (s.code [])) = _
        rw [Store.code_nil]
        rfl
      · change unit (c.v (s.code ([] ++ [])) 0 (s.code [])) = _
        rw [List.append_nil, Store.code_nil, base]
        rfl

theorem quote_ok {k : ℕ} (h : c.quoteTest k a d = true) :
    divCheck (price ^ 2 * unit (c.z a d)) ((1 - price) ^ 2) ((k : ℚ) / (2 ^ 36 : ℕ)) = true := by
  have cmp : (k : ℚ) * 49463089 * 2 ^ 44 ≤ 8803089 * (c.z a d) * 2 ^ 36 := by exact_mod_cast Nat.ble_eq.mp h
  rw [divCheck, decide_eq_true_eq]
  unfold unit price
  refine ⟨by norm_num, by positivity, ?_⟩
  have e : (k : ℚ) / (2 ^ 36 : ℕ) * (1 - 2967 / 10000) ^ 2 = k * 49463089 * 2 ^ 44 / (100000000 * 2 ^ 80) := by
    push_cast; ring
  have f : (2967 / 10000 : ℚ) ^ 2 * (c.z a d / 2 ^ 44) = 8803089 * (c.z a d) * 2 ^ 36 / (100000000 * 2 ^ 80) := by ring
  rw [e, f]
  exact div_le_div_of_nonneg_right cmp (by positivity)

theorem letter_ok (w : s.Catalog) (all : ∀ a < 197, ∀ d < reachOf a, c.pairTest s a d = true)
    (base : c.v 0 0 0 = c.z 0 0) {values n m : ℕ} (h : ∀ d < 197, c.letterTest s values n m d = true)
    {d a : Tree} {i : ℕ} (e : s.letter (s.code (MaskedJoins.children d)) (s.code (MaskedJoins.children a)) = i + 1) :
    i < m ∧ (c.grid s).Quote price 7 8 d a ((field 44 values (n + (i + 1)) : ℚ) / (2 ^ 36 : ℕ)) := by
  have inside : s.code (MaskedJoins.children d) < 197 ∧ s.code (MaskedJoins.children a) < 197 := by
    rw [Store.letter, pick_eq] at e
    split at e
    · next h => rwa [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
    · cases e
  have t := below_iff.mp (h _ inside.1) _ inside.2
  have t : (Nat.rec true (fun _ _ => _) (s.letter _ _) : Bool) = true := t
  rw [e] at t
  have t : (Nat.ble _ _ && (Nat.ble _ _ && _)) = true := t
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at t
  obtain ⟨le, reg, q⟩ := t
  refine ⟨le, .inr ⟨certified w all base _ _ ?_, ?_⟩⟩
  · obtain ⟨hd, ed⟩ := w.of_code (by omega : s.code (MaskedJoins.children d) < 626)
    obtain ⟨ha, ea⟩ := w.of_code (by omega : s.code (MaskedJoins.children a) < 626)
    have md := (w.write _ hd).2.1
    have ma := (w.write _ ha).2.1
    have := (fewer_iff _ _ (by omega)).mp (Nat.lt_of_succ_le reg)
    have := (small_iff _).mpr inside.1
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · exact quote_ok q

end Costs
end Growth1324.Lower.ForestTable
