import Tests.Paper.DataDefinitions
import Growth1324.Lower.Finite.Runs.KeptLowerBounds

/-! # Section 4.1, Proposition 14, the first half of the lower bound -/

namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
noncomputable section

def level (n : ℕ) : Finset Forest := (layer (n+1)).filter (fun F ↦ nodes F = n)
def rhoPlus (F : Forest) : ℝ := ∏ j ∈ Finset.Icc 1 (nodes F), law.rateAt F j
def Mplus (a b : ℕ) : ℝ :=
  z ^ (a+b) * ∑ T ∈ level a, ∑ U ∈ level b,
    shuffles (T,U.mirror) * rhoPlus T.mirror * rhoPlus U

end
end PaperLower

namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind Domino.Predictor
open Domino.Checker Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Domino.Motif.Bind.Ticks.Real (ps seed)
open Domino.Motif.Bind.Ticks.Full (sheet)
open Finset
noncomputable section

/-! ### From the representative inequalities to every pair of paid rows -/

theorem rate_z : Cuts.rate Join.grid = z := by
  rw [rate_frac]
  norm_num [z, g]

private theorem den_g₀ : den Join.grid root8 = g₀ := by
  rw [den_eq root_ok, rate_z, g₀, χ, z, one_div, inv_inv]

private theorem unit_step : 1 + coefficient Join.grid root8 [] = χ := by
  rw [Jump.coefficient_nil root_ok, χ, ← rate_z, Jump.origin root_ok, Jump.turn]
  ring

private theorem chi_nn : 0 ≤ χ := by
  rw [← unit_step]
  exact add_nonneg zero_le_one (Jump.coefficient_nn root_ok _)

private theorem inner_path (p : Code) (ks : List ℕ)
    (ok : ∀ t : Fin ks.length, 0 < ks.get t ∧
      ks.get t < (Copy.erases p (ks.take t.val)).length) :
    Copy.inner p ks = true := by
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih =>
    rw [Copy.inner, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨ok ⟨0, Nat.succ_pos _⟩, ih _ ?_⟩
    intro t
    exact ok t.succ

private theorem rep_whole (h : L2) (i : Rep) : Whole (rep i) := by
  obtain ⟨F,e⟩ := (h.2.1 i).1
  rw [← e]
  exact Context.code_whole F

private theorem row_budget (i : Option PaidRow) : LowerTop.prices.budget i =
    tick (Assembly.budgetOf sheet seed i) := by rfl

private theorem seed_budget : LowerTop.prices.budget none = B (origin none) := by
  rw [row_budget, tick, Assembly.budgetOf, Assembly.markOf, Int.cast_natCast,
    B, origin, Assembly.sourceOf]

theorem row_score (i j : Option PaidRow) :
    LowerTop.prices.score i j = px (origin i) * px (origin j) +
      py (origin i) * py (origin j) := by
  have raw : LowerTop.prices.score i j =
      ((dot (ps.get (origin i)).2 (ps.get (origin j)).2 : ℤ) : ℝ) / scale := by
    cases i <;> cases j <;> rfl
  rw [raw]
  simp only [px, py, Chart.xCoord, Chart.yCoord, dot, scale, Int.cast_add,
    Int.cast_mul, Nat.cast_ofNat]
  ring

private theorem label_at (l : List Copy.Line) (j : Fin l.length) :
    l[j].label = (l.get j).label := rfl

private theorem row_route (h : L2) (j : Option PaidRow) :
    ∃ t : ℝ, Copy.Route root8 (rep (origin j)) (LowerTop.prices.code j) t ∧
      LowerTop.prices.budget j ≤ B (origin j) * t := by
  cases j with
  | none =>
    refine ⟨1, ?_, by rw [seed_budget, mul_one]⟩
    rw [h.1]
    exact .refl
  | some j =>
    obtain ⟨⟨G,_,he⟩,_,inside,wide,fac,_,down⟩ := h.2.2.2 j
    have whole : Whole (row j).label := he ▸ Context.code_whole G
    have route := Copy.route root8 (row j).path whole
      (inner_path _ _ inside) (Lift.of_wider wide)
    have budget : LowerTop.prices.budget (some j) = mass j := rfl
    have code : LowerTop.prices.code (some j) = (row j).label := by
      dsimp only [LowerTop.prices, LowerTop.pricesOf, Assembly.copiesOf, Assembly.wholeCopies,
        Jump.Prices.Copies.prices, Copy.Sheet.table, Jump.Prices.ofPaths, Jump.Prices.ofLists,
        Copy.Sheet.copies, Copy.Line.copy, row]
      exact label_at sheet.rows j
    rw [budget, code]
    exact ⟨_, route, down.trans (mul_le_mul_of_nonneg_left fac
      (h.2.1 (origin (some j))).2.1.le)⟩

theorem prices_checked (h : L2) :
    LowerTop.prices.Checked (Cuts.rate Join.grid) (den Join.grid root8) := by
  intro i j
  obtain ⟨s,hs,bi⟩ := row_route h i
  obtain ⟨t,ht,bj⟩ := row_route h j
  have pair := h.2.2.1 (origin i) (origin j)
  rw [← rate_z, ← den_g₀] at pair
  rw [row_score]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul bi bj (LowerTop.prices.nn j) ((LowerTop.prices.nn i).trans bi))
    (Real.exp_pos _).le) ?_
  have nn := mul_nonneg (zero_le_one.trans (hs.one_le root_ok))
    (zero_le_one.trans (ht.one_le root_ok))
  refine le_trans ?_ (hs.pair_le root_ok ht (rep_whole h _) (rep_whole h _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left pair nn)
  exact le_of_eq (by ring)

/-! ### Ordinary and marked increments

The width test is common to the two increments. A complete suffix sees every
intermediate gap in the subtraction defining the bill. -/

private def weights (d : Rep → ℚ) (i : Option PaidRow) : ℝ := d (origin i)

private def D (d : Rep → ℚ) (f : Forest) : Driver :=
  LowerTop.assignment.process (weights d) root_ok law f

private def debit (d : Rep → ℚ) (p : Code) :=
  LowerTop.assignment.debit (Cuts.rate Join.grid) (den Join.grid root8) (weights d) p

private def start (d : Rep → ℚ) := LowerTop.assignment.start (weights d)

private theorem empty_value (d : Rep → ℚ) : aEmpty d = χ + start d := by
  have e : LowerTop.assignment.seed = none := rfl
  unfold aEmpty start Assignment.start
  rw [e]
  simp only [Jump.Prices.atom, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
    seed_budget, weights]

private theorem increments (d : Rep → ℚ) (f : Forest) {i n : ℕ}
    (hi : i ≤ n) (hn : n < nodes f) :
    let p := Context.code f
    let q := part p i (n+1)
    (D d f).Q i (n+1) = (if i = n then χ else 0) +
      (if n+1 - width p (n+1) ≤ i then coefficient Join.grid root8 q else 0) ∧
    (D d f).bill i (n+1) = (if i = n then start d else 0) +
      (if n+1 - width p (n+1) ≤ i then debit d q else 0) := by
  intro p q
  constructor
  · change Frozen.ordinary p (Cuts.rate Join.grid) (den Join.grid root8) i (n+1) = _
    rw [Assignment.ordinary_eq _ _ _ hi (by rwa [show p = Context.code f from rfl,
      Context.code_length]), ← unit_step]
    rfl
  · exact LowerTop.assignment.bill (weights d) root_ok law f hi hn

private theorem final_increments (d : Rep → ℚ) (G : Forest) {k : ℕ} (hk : k < nodes G) :
    (D d G).Q k (nodes G) = o G k ∧
    (D d G).bill k (nodes G) = (if k+1 = nodes G then start d else 0) +
      debit d (part (Context.code G) k (nodes G)) := by
  have w := (Context.code_whole G).2
  rw [Context.code_length] at w
  have hi := increments d G (i := k) (n := nodes G - 1) (by omega) (by omega)
  dsimp only at hi
  rw [show nodes G - 1 + 1 = nodes G by omega, w, Nat.sub_self,
    ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _)] at hi
  simp only [show k = nodes G - 1 ↔ k+1 = nodes G by omega] at hi
  unfold coefficient at hi
  rw [rate_z, den_g₀] at hi
  exact hi

private theorem mark_interval (d : Rep → ℚ) (f : Forest) {k j : ℕ}
    (lt : k < j) (le : j ≤ nodes f) :
    (D d f).M k j = barNu d (part (Context.code f) k j) := by
  change (if k < j then ∑ i, LowerTop.assignment.table (Cuts.rate Join.grid)
    (den Join.grid root8) (Jump.suffix ((Context.code f).take j) k) i * weights d i
    else 0) = _
  rw [ite_eq_left lt, Assignment.block _ (by rwa [Context.code_length]), rate_z, den_g₀]
  rfl

private theorem final_bill (d : Rep → ℚ) (G : Forest) {k : ℕ} (hk : k < nodes G) :
    (D d G).bill k (nodes G) = bill d G k := by
  rw [Driver.bill, mark_interval d G hk le_rfl, bill]
  apply congrArg (fun x : ℝ => barNu d (part (Context.code G) k (nodes G)) - x)
  have sub : Ioo k (nodes G) ⊆ range (nodes G) :=
    fun _ hl => mem_range.mpr (mem_Ioo.mp hl).2
  rw [← sum_subset sub (f := fun l => (D d G).M k l * (D d G).Q l (nodes G))
    (fun l hl no => by
      have h : l ≤ k := le_of_not_gt fun h => no (mem_Ioo.mpr ⟨h,mem_range.mp hl⟩)
      rw [(D d G).strict _ _ h, zero_mul])]
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨a,b⟩ := mem_Ioo.mp hl
  rw [mark_interval d G a b.le, (final_increments d G b).1]

private theorem suffix_cost (d : Rep → ℚ) {f q G : Forest} {n t k : ℕ}
    (gap : (Context.gaps f ++ [f])[n+1]? = some q)
    (prom : Promotes q G) (endAt : t + nodes G = n+1)
    (bound : n < nodes f) (hk : k < nodes G) :
    (D d f).Q (t+k) (n+1) = o G k ∧
    (D d f).combined (t+k) (n+1) = o G k + bill d G k := by
  have inc := increments d f (i := t+k) (by omega) bound
  dsimp only at inc
  have w := Context.gap_width gap
  have live : n+1 - width (Context.code f) (n+1) ≤ t+k := by
    rw [w]; have := prom.le; omega
  have win := Ledger.window gap prom (show t+k ≤ n+1 by omega) (by omega)
  rw [show nodes G - (n+1-(t+k)) = k by omega, ← Context.trim_code hk.le] at win
  simp only [ite_eq_left live, win, show t+k = n ↔ k+1 = nodes G by omega] at inc
  have fin := final_increments d G hk
  rw [final_bill d G hk] at fin
  have co : coefficient Join.grid root8 (part (Context.code G) k (nodes G)) =
      retained z (part (Context.code G) k (nodes G)) [] / g₀ := by
    rw [coefficient, rate_z, den_g₀]
  have eq : (D d f).Q (t+k) (n+1) = o G k := by rw [inc.1, co, o]
  exact ⟨eq, congrArg₂ (· + ·) eq (inc.2.trans fin.2.symm)⟩

private theorem empty_gap (d : Rep → ℚ) {f : Forest} {n : ℕ} (hn : n < nodes f)
    (gap : (Context.gaps f ++ [f])[n+1]? = some .nil) :
    (∀ i < n, (D d f).Q i (n+1) = 0 ∧ (D d f).bill i (n+1) = 0) ∧
    aEmpty d ≤ (D d f).combined n (n+1) ∧ χ ≤ (D d f).Q n (n+1) := by
  have eq (i : ℕ) (hi : i ≤ n) := increments d f hi hn
  have w := Context.gap_width gap
  constructor
  · intro i hi
    simpa only [w, nodes, Nat.sub_zero, ite_eq_right hi.ne,
      ite_eq_right (show ¬ n+1 ≤ i by omega), add_zero] using eq i hi.le
  have last := eq n le_rfl
  simp only [w, nodes, Nat.sub_zero,
    ite_eq_right (Nat.not_succ_le_self n), add_zero] at last
  rw [Driver.combined, last.1, last.2, empty_value]
  exact ⟨le_rfl,le_rfl⟩

private theorem combined_nn {d : Rep → ℚ} (sign : G3 d)
    (a0 : 0 ≤ aEmpty d) (f : Forest) {i n : ℕ} (hi : i ≤ n) (hn : n < nodes f) :
    0 ≤ (D d f).combined i (n+1) := by
  let p := Context.code f
  let q := part p i (n+1)
  have len : q.length = n+1-i := by
    unfold q p
    rw [length_part, Context.code_length]
    omega
  have inc := increments d f hi hn
  dsimp only at inc
  rw [Driver.combined, inc.1, inc.2, add_add_add_comm]
  have nn : 0 ≤ (if i = n then χ else 0) + (if i = n then start d else 0) := by
    split
    · rwa [← empty_value]
    · simp
  by_cases live : n+1 - width p (n+1) ≤ i
  · rw [ite_eq_left live, ite_eq_left live]
    cases e : LowerTop.assignment.pick q with
    | none =>
      have z0 : debit d q = 0 := LowerTop.assignment.debit_zero _ _ _ (by omega) e
      rw [z0, add_zero]
      exact add_nonneg nn (Jump.coefficient_nn root_ok _)
    | some x =>
      obtain ⟨G,hG,ne,eq⟩ := (LowerTop.assignment.valid e).2
      have pick : LowerTop.assignment.pick = sheet.pick := by
        dsimp only [LowerTop.assignment, LowerTop.pickedOf, Assembly.assignmentOf, copyAssignment]
      rw [pick] at e
      have hit := e
      obtain ⟨j,_,ej⟩ := sheet.pick_label hit
      have pay := sign G ⟨⟨hG,ne⟩,j,ej.trans eq.symm⟩
      have sizeG : nodes G = n+1-i := by rw [← Context.code_length, eq, len]
      have hk : 0 < nodes G := by omega
      have fin := (final_increments d G hk).2
      rw [final_bill d G hk] at fin
      have part0 : part (Context.code G) 0 (nodes G) = q := by
        rw [← Context.code_length G]
        exact (Context.code_whole G).1.full.trans eq
      have co : retained z q [] / g₀ = coefficient Join.grid root8 q := by
        rw [coefficient, rate_z, den_g₀]
      rw [fin, o, part0, co, add_add_add_comm] at pay
      simp only [show 0+1 = nodes G ↔ i = n by omega] at pay
      exact pay
  · rw [ite_eq_right live, ite_eq_right live, add_zero, add_zero]
    exact nn

/-! ### Following the actual record through a retained suffix -/

open Domino.Motif.Frozen (stateAt)

private abbrev menu := Rule.Real.menu

private def state (s : Record) : GapState :=
  if s.trigger = .nil then none else
    if s.depth ≤ 4 then some (s.depth,menu.label s.trigger,menu.hidden s.trigger) else none

private theorem state_valid (s : Record) : valid (state s) := by
  unfold state
  split
  · trivial
  rename_i ne
  split
  · exact ⟨by assumption, (menu.label_spec _).1, menu.label_ne ne⟩
  trivial

private theorem state_actual (s : Record) :
    stateRate (state s) = law.actual s.trigger s.depth := by
  unfold state
  split
  · rename_i eq
    rw [eq, (law.known menu.empty).1, law.virtual]
    rfl
  split
  · rfl
  rename_i big
  rw [Frozen.actual, law.tail _ _ (menu.label_spec _).1 _ (lt_of_not_ge big)]
  rfl

private theorem state_advance (s : Record) : state s.advance = nextGap (state s) := by
  obtain ⟨F,i⟩ := s
  by_cases emp : F = .nil
  · subst F
    rfl
  by_cases small : i ≤ 4
  · by_cases inner : i < 4
    · simp [state, Record.advance, emp, small, nextGap, inner, show i+1 ≤ 4 by omega]
    · simp [state, Record.advance, emp, small, nextGap, inner, show ¬ i+1 ≤ 4 by omega]
  simp [state, Record.advance, emp, small, nextGap, show ¬ i+1 ≤ 4 by omega]

private theorem finite_states {S : Set GapState}
    (hs : ∀ s ∈ S, s = none ∨ ∃ i F b, s = some (i,F,b) ∧ F ∈ labels ∧ i ≤ 4) :
    S.Finite := by
  suffices aux : ∀ l : Finset Forest,
      (∀ s ∈ S, s = none ∨ ∃ i F b, s = some (i,F,b) ∧ F ∈ l ∧ i ≤ 4) →
      S.Finite from aux labels hs
  intro l ok
  let T : Finset GapState :=
    insert none ((range 5 ×ˢ (l ×ˢ (univ : Finset Bool))).image some)
  apply T.finite_toSet.subset
  intro s h
  change s ∈ T
  rcases ok s h with rfl | ⟨i,F,b,rfl,hF,hi⟩
  · exact mem_insert_self _ _
  apply mem_insert_of_mem
  exact mem_image.mpr ⟨(i,F,b),mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_product.mpr ⟨hF,mem_univ _⟩⟩,rfl⟩

private theorem possible_finite (m : Bool) (G : Forest) (k : ℕ) :
    (possible m G k).Finite := by
  induction k with
  | zero =>
    apply finite_states
    rw [possible]
    rintro s (e | ⟨i,F,b,e,hF,hi,_⟩)
    · exact .inl e
    exact .inr ⟨i,F,b,e,hF.1,hi⟩
  | succ k ih =>
    rw [possible]
    split
    · exact ih.image nextGap
    split
    · apply finite_states
      rintro s ⟨F,b,hF,_,e⟩
      exact .inr ⟨0,F,b,e,hF.1,Nat.zero_le _⟩
    exact Set.finite_singleton _

private theorem read_entry {G : Forest} {k : ℕ} {x : Context.Entry}
    (hx : (Context.trace G)[k]? = some x) : entryAt G k = x := by
  rw [entryAt, List.getD_eq_getElem?_getD, hx]
  rfl

private theorem state_possible {f q : Forest} {j t k : ℕ}
    (gap : (Context.gaps f ++ [f])[j]? = some q)
    (off : t + nodes (menu.label q) = j) (hk : k < nodes (menu.label q)) :
    state (stateAt f (t+k)) ∈ possible (menu.hidden q) (menu.label q) k := by
  induction k with
  | zero =>
    rw [Nat.add_zero, possible]
    have h := Hint.origin menu gap off hk
    rw [Hint.read, Hint.Valid] at h
    unfold state
    split
    · exact Or.inl rfl
    rename_i ne
    split
    · rename_i small
      refine Or.inr ⟨_,_,_,rfl,⟨(menu.label_spec _).1,menu.label_ne ne⟩,small,?_⟩
      by_cases e : menu.hidden q = true
      · exact .inr e
      exact .inl (by simpa only [ite_eq_right e] using h.1)
    exact Or.inl rfl
  | succ k ih =>
    obtain ⟨x,r,hx,hr,pr,eq⟩ := Hint.entry menu gap off hk
    rw [← Nat.add_assoc] at hr ⊢
    rw [possible, read_entry hx, Hint.state hr, Record.next]
    by_cases emp : x.2 = .nil
    · have er := (eq (.inr (Hint.exact_empty hx emp))).1.trans emp
      rw [ite_eq_left er, ite_eq_left emp, state_advance]
      exact ⟨_,ih (by omega),rfl⟩
    have ne := Hint.trigger ((menu.label_spec r).2.1.trans pr) emp
    rw [ite_eq_right ne, ite_eq_right emp]
    have now : state ⟨r,0⟩ = some (0,menu.label r,menu.hidden r) := by
      simp only [state, ite_eq_right ne, Nat.zero_le, ite_true]
    rw [now]
    split
    · exact ⟨_,_,⟨(menu.label_spec r).1,menu.label_ne ne⟩,pr,rfl⟩
    rename_i exactMode
    have disj : menu.hidden q = false ∨ x.1 = false := by
      cases a : menu.hidden q
      · exact .inl rfl
      exact .inr (Bool.eq_false_iff.mpr fun e => exactMode ⟨a,e⟩)
    obtain ⟨e,b⟩ := eq disj
    have mem : r ∈ menu.labels := by simpa [Menu.hidden] using b
    rw [menu.exact_label mem, b, e]
    exact Set.mem_singleton _

private theorem rate_le {f q : Forest} {j t k : ℕ}
    (gap : (Context.gaps f ++ [f])[j]? = some q)
    (off : t + nodes (menu.label q) = j) (hk : k < nodes (menu.label q)) :
    law.rateAt f (t+k) ≤ u (menu.hidden q) (menu.label q) k :=
  le_csSup ((possible_finite _ _ _).image stateRate).bddAbove
    ⟨_,state_possible gap off hk,state_actual _⟩

private theorem least_le (h : GapState → ℚ) {f q : Forest} {j t k : ℕ}
    (gap : (Context.gaps f ++ [f])[j]? = some q)
    (off : t + nodes (menu.label q) = j) (hk : k < nodes (menu.label q)) :
    leastHat h (menu.hidden q) (menu.label q) k ≤ (h (state (stateAt f (t+k))) : ℝ) :=
  csInf_le ((possible_finite _ _ _).image (fun s => (h s : ℝ))).bddBelow
    ⟨_,state_possible gap off hk,rfl⟩

private theorem hat_nn {h : GapState → ℚ} (ok : G2 h) (s : Record) :
    0 ≤ (h (state s) : ℝ) := by
  exact_mod_cast ok.1 _ (state_valid s)

private theorem rate_positive (h₁ : L1) (f : Forest) (i : ℕ) : 0 < law.rateAt f i := by
  obtain ⟨_,_,_,_,pos,above⟩ := h₁
  have good (s : GapState) (hs : valid s) : 0 < stateRate s := by
    cases s with
    | none => exact pos
    | some p =>
      obtain ⟨k,G,m⟩ := p
      obtain ⟨hk,hG⟩ := hs
      exact pos.trans_le (above G hG m k hk)
  rw [Frozen.rateAt, ← state_actual]
  exact good _ (state_valid _)

private theorem run_payment {d : Rep → ℚ} {h : GapState → ℚ}
    (tail : G4 d h) (step : G5 d h) (s : GapState) (hs : valid s) :
    (1 + (h (nextGap s) : ℝ)) * stateRate (nextGap s) ≤
      aEmpty d + χ * (h s : ℝ) := by
  cases s with
  | none => exact tail.1
  | some x =>
    obtain ⟨i,G,m⟩ := x
    obtain ⟨hi,hG⟩ := hs
    rw [nextGap]
    split
    · exact step G hG m i (by omega)
    have e : i = 4 := by omega
    subst i
    exact tail.1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by exact_mod_cast tail.2 G hG m) chi_nn))

/-! ### A pass on a suffix and a refresh at an earlier gap -/

private theorem value_bound {d : Rep → ℚ} {f q G : Forest} {t n : ℕ}
    {U e : ℕ → ℝ} {v : ℝ} (h₁ : L1)
    (gap : (Context.gaps f ++ [f])[n+1]? = some q)
    (prom : Promotes q G) (endAt : t + nodes G = n+1)
    (bound : n < nodes f) (val : IsValue d G U e v)
    (rates : ∀ k < nodes G, law.rateAt f (t+k) ≤ U k)
    (prev : ∀ k < nodes G, e k ≤ (D d f).h (t+k))
    (nn : ∀ i ≤ n, 0 ≤ (D d f).h i)
    (safe : ∀ i ≤ n, 0 ≤ (D d f).combined i (n+1)) :
    v * (D d f).Z n ≤ (D d f).W (n+1) := by
  obtain ⟨V,zero,last,pos,step⟩ := val
  let A := D d f
  have qnn (i : ℕ) : 0 ≤ A.Q i (n+1) := Frozen.ordinary_nonneg root_ok _ _ _
  have check (i : ℕ) (hi : i ≤ n) :
      V (i+1-t) ≤ V (i-t) / A.r i + A.combined i (n+1) + A.Q i (n+1) * A.h i := by
    by_cases lt : i < t
    · rw [Nat.sub_eq_zero_of_le (show i+1 ≤ t by omega), Nat.sub_eq_zero_of_le lt.le,
        zero, zero_div, zero_add]
      exact add_nonneg (safe i hi) (mul_nonneg (qnn i) (nn i hi))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
    have hk : k < nodes G := by omega
    obtain ⟨_,en,pass⟩ := step k hk
    obtain ⟨oq,inc⟩ := suffix_cost d gap prom endAt bound hk
    rw [show t+k+1-t = k+1 by omega, show t+k-t = k by omega]
    refine pass.trans (add_le_add (add_le_add ?_ inc.ge) ?_)
    · exact div_le_div_of_nonneg_left (pos k hk.le) (rate_positive h₁ f _) (rates k hk)
    exact mul_le_mul oq.ge (prev k hk) en (qnn _)
  let P : A.Pass n :=
    { upper := A.r
      lower := A.h
      step := fun i => A.Q i (n+1)
      inc := fun i => A.combined i (n+1)
      V := fun i => V (i-t)
      start := by rw [Nat.zero_sub, zero]
      nn := fun i hi => pos _ (by omega)
      rate := fun _ _ => .inr le_rfl
      residual := nn
      ordinary := fun i _ => ⟨qnn i,le_rfl⟩
      charge := fun i hi => ⟨safe i hi,le_rfl⟩
      pass := check }
  have h := A.predict P (fun _ _ => le_rfl)
  change V (n+1-t) * A.Z n ≤ A.W (n+1) at h
  rwa [show n+1-t = nodes G by omega, last] at h

private theorem relax {A : Driver} {n : ℕ} {v cap : ℝ}
    (upper : A.r (n+1) ≤ cap) (nn : 0 ≤ v)
    (pay : ∀ H : ℝ, (1+H) * A.r (n+1) ≤ v → H ≤ A.h (n+1)) :
    v / cap - 1 ≤ A.h (n+1) := by
  refine le_trans (sub_le_sub (div_le_div_of_nonneg_left nn (A.positive _) upper)
    (le_refl (1 : ℝ))) (pay _ ?_)
  rw [show 1 + (v / A.r (n+1) - 1) = v / A.r (n+1) by ring,
    div_mul_cancel₀ _ (A.positive _).ne']

private theorem refresh {d : Rep → ℚ} {h : GapState → ℚ} {f q : Forest}
    {n t : ℕ} {e : ℕ → ℝ}
    (h₁ : L1) (sign : G3 d) (a0 : 0 ≤ aEmpty d)
    (gap : (Context.gaps f ++ [f])[n+1]? = some q)
    (off : t + nodes (menu.label q) = n+1) (bound : n < nodes f)
    (floors : Floors d h (menu.hidden q) (menu.label q) e)
    (hist : ∀ i ≤ n, (h (state (stateAt f i)) : ℝ) ≤ (D d f).h i)
    (nn : ∀ i ≤ n, 0 ≤ (D d f).h i) :
    ∀ k < nodes (menu.label q), e k ≤ (D d f).h (t+k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have old := (least_le h gap off hk).trans (hist _ (by omega))
    cases k with
    | zero => exact floors.2.1.trans old
    | succ k =>
      obtain ⟨x,r,hx,hr,pr,eq⟩ := Hint.entry menu gap off hk
      have update := floors.2.2 (k+1) (by omega) hk
      rw [read_entry hx] at update
      dsimp only at update
      have upper := rate_le gap off hk
      rw [← Nat.add_assoc] at hr upper old ⊢
      have cap : (D d f).r (t+k+1) ≤ u (menu.hidden q) (menu.label q) (k+1) := upper
      by_cases emp : x.2 = .nil
      · rw [ite_eq_left emp] at update
        have er := (eq (.inr (Hint.exact_empty hx emp))).1.trans emp
        rw [er] at hr
        obtain ⟨skip,ha,hb⟩ := empty_gap d (by omega) hr
        have en := floors.1 k (by omega)
        rw [Nat.add_sub_cancel] at update
        refine update.trans (max_le old (relax cap (add_nonneg a0 (mul_nonneg chi_nn en)) ?_))
        exact fun _ => (D d f).empty_update skip ha chi_nn hb en (ih k (by omega) (by omega))
      rw [ite_eq_right emp] at update
      obtain ⟨v,val,le⟩ := update
      have vp : 0 ≤ v := by
        obtain ⟨V,_,last,pos,_⟩ := val
        exact (pos _ le_rfl).trans_eq last
      refine le.trans (max_le old (relax cap vp ?_))
      have sz : nodes x.2 ≤ k+1 := by
        have e' : (Context.gaps (menu.label q) ++ [menu.label q])[k+1]? = some x.2 := by
          rw [List.getElem?_append_left (by rwa [Context.gap_length]), Context.gaps,
            List.getElem?_map, hx]
          rfl
        have := Context.gap_barrier e'
        omega
      let b := k+1 - nodes x.2
      have len : b + nodes x.2 = k+1 := Nat.sub_add_cancel sz
      have y := value_bound (t := t+b) h₁ hr ((menu.label_spec r).2.1.trans pr)
        (by omega) (by omega) val
        (fun i hi => by
          rw [Nat.add_assoc]
          exact rate_le gap off (show b+i < nodes (menu.label q) by omega))
        (fun i hi => by
          rw [Nat.add_assoc]
          exact ih (b+i) (by omega) (by omega))
        (fun i hi => nn i (by omega))
        (fun i hi => combined_nn sign a0 f hi (by omega))
      exact fun _ => (D d f).payment y

/-! ### From the six site conditions to the network tests -/

private theorem renewal (h₁ : L1) (h₂ : L2) {a : Fin 80} {d : Rep → ℚ} {h : GapState → ℚ}
    (pay : G1 a d) (initial : G2 h) (sign : G3 d) (tail : G4 d h)
    (step : G5 d h) (terminal : G6 d h) (f : Forest) (j : ℕ) (hj : j ≤ nodes f) :
    (D d f).Z j ≤ (D d f).W j := by
  have a0 : 0 ≤ aEmpty d := add_nonneg chi_nn
    (mul_nonneg (h₂.2.1 _).2.1.le (by exact_mod_cast (pay (origin none)).1))
  have paid : ∀ i ≤ nodes f, (h (state (stateAt f i)) : ℝ) ≤ (D d f).h i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      cases i with
      | zero =>
        rw [Driver.initial_h]
        change (h none : ℝ) ≤ 1
        exact_mod_cast initial.2
      | succ n =>
        have hist : ∀ i ≤ n, (h (state (stateAt f i)) : ℝ) ≤ (D d f).h i :=
          fun i le => ih i (by omega) (by omega)
        have nn : ∀ i ≤ n, 0 ≤ (D d f).h i :=
          fun i le => (hat_nn initial _).trans (hist i le)
        have hn : n < (Frozen.visits f).length := by rwa [Frozen.visits_length]
        have gap := Frozen.visited f hn
        let q := (Frozen.visits f)[n]
        by_cases emp : q = .nil
        · change (Frozen.visits f)[n] = .nil at emp
          rw [emp] at gap
          obtain ⟨skip,ha,hb⟩ := empty_gap d hi gap
          have adv : stateAt f (n+1) = (stateAt f n).advance := by
            rw [Hint.state gap, Record.next, ite_eq_left rfl]
          refine (D d f).empty_update skip ha chi_nn hb (hat_nn initial _) (hist n le_rfl) ?_
          change (1 + (h (state (stateAt f (n+1))) : ℝ)) * law.rateAt f (n+1) ≤ _
          rw [Frozen.rateAt, ← state_actual, adv, state_advance]
          exact run_payment tail step _ (state_valid _)
        obtain ⟨e,v,floors,val,last⟩ := terminal (menu.label q)
          ⟨(menu.label_spec q).1,menu.label_ne emp⟩ (menu.hidden q)
        have len : nodes q ≤ n+1 := by
          have b := Context.gap_barrier gap
          unfold q
          omega
        have off := Nat.sub_add_cancel ((menu.label_spec q).2.1.le.trans len)
        have prev := refresh h₁ sign a0 gap off hi floors hist nn
        have y := value_bound h₁ gap (menu.label_spec q).2.1 off hi val
          (fun _ hk => rate_le gap off hk) prev nn (fun _ hle => combined_nn sign a0 f hle hi)
        apply (D d f).payment y
        change (1 + (h (state (stateAt f (n+1))) : ℝ)) * law.rateAt f (n+1) ≤ v
        change (Context.gaps f ++ [f])[n+1]? = some q at gap
        rw [Frozen.rateAt, Hint.state gap, Record.next, ite_eq_right emp]
        simpa only [state, ite_eq_right emp, Nat.zero_le, ite_true, Frozen.actual] using last
  have nn := (hat_nn initial _).trans (paid j hj)
  rw [Driver.h, sub_nonneg, le_div_iff₀ ((D d f).Z_pos _), one_mul] at nn
  exact nn

def coord (j : Option PaidRow) := X (origin j)

theorem score_range (h₂ : L2) (j : Option PaidRow) :
    coord j ∈ Transport.scores :=
  (h₂.2.1 _).2.2

theorem tests (h₁ : L1) (h₂ : L2) (h₃ : L3) (f : Forest) :
    (law.network root_ok (LowerTop.assignment.rows _ _) coord (score_range h₂) f).Tests := by
  intro j a
  obtain ⟨d,h,pay,initial,sign,tail,step,terminal⟩ := h₃ a
  let point (i : Option PaidRow) :=
    Transport.response (coord i - Transport.Gibbs.site a)
  have fits (i : Option PaidRow) : weights d i ≤
      Transport.Gibbs.Network.trial (coord i - Transport.Gibbs.site a) (point i) :=
    (pay (origin i)).2
  let E : (law.network root_ok (LowerTop.assignment.rows _ _) coord
      (score_range h₂) f).Billing a :=
    { driver := D d f
      rates := fun i => by
        apply law.prefix_product f _ (fun _ _ => rfl)
        rw [← Context.code_length f]
        exact Nat.le_of_lt_succ i.isLt
      runs := fun _ => rfl
      point := fun _ i => point i.2
      feasible := fun _ _ => (Transport.optimal _).1
      lower := fun j i hij => by
        have lt : i.val < j.val := hij
        simp only [D, Assignment.process, Frozen.driver, Frozen.network, Jump.sampler,
          ite_eq_left lt]
        exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (fits k)
          ((LowerTop.assignment.rows _ _ _).nn root_ok k) }
  have le : j.val ≤ nodes f := by
    rw [← Context.code_length f]
    exact Nat.le_of_lt_succ j.isLt
  exact (E.rates j).symm.trans_le
    ((renewal h₁ h₂ pay initial sign tail step terminal f j.val le).trans (E.upper j))

/-! ### The two fixed levels, with the second forest reflected -/

theorem rate_product (F : Forest) : Real.exp (law.finalLog F) = rhoPlus F := by
  have prod (i : ℕ) (hi : i ≤ nodes F) :
      law.prefixZ F i = ∏ j ∈ Icc 1 i, law.rateAt F j := by
    induction i with
    | zero =>
      simp [Frozen.prefixZ, Frozen.scanLog]
    | succ i ih =>
      rw [prod_Icc_succ_top (by omega), law.prefix_step F hi, ih (by omega)]
  rw [← law.prefixZ_end, Real.exp_log (law.prefixZ_pos _ _)]
  exact prod _ le_rfl

def reflect : Pair ↪ Pair where
  toFun p := (p.1,p.2.mirror)
  inj' := by
    rintro ⟨x,y⟩ ⟨u,v⟩ e
    have eq := congrArg (fun r : Pair => (r.1,r.2.mirror)) e
    simpa only [Forest.mirror_mirror] using eq

theorem at_levels (a b : ℕ) :
    Mplus a b = ∑ p ∈ ((level a ×ˢ level b).map reflect),
      law.finalMass (Cuts.rate Join.grid) p := by
  rw [Mplus, sum_map, sum_product, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [mul_sum]
  refine sum_congr rfl fun U hU => ?_
  have ta := (mem_filter.mp hT).2
  have ub := (mem_filter.mp hU).2
  change _ = law.finalMass (Cuts.rate Join.grid) (T,U.mirror)
  simp only [Frozen.finalMass, Motif.size, nodes_mirror, Forest.mirror_mirror, ta, ub,
    rate_z, rate_product]
  ring

/-- Proposition 14. The printed label, price and site conditions bound the total
mass at each pair of sizes with positive sum under the strict growth hypothesis. -/
theorem proposition14 :
    L1 → L2 → L3 → Domino.stanleyWilf1324 < g →
      ∀ a b : ℕ, (a,b) ≠ (0,0) → Mplus a b ≤ 4 := by
  intro h₁ h₂ h₃ low a b ne
  have pos : 0 < a+b := by
    by_contra! h
    exact ne (Prod.ext (show a = 0 by omega) (show b = 0 by omega))
  rw [at_levels]
  refine law.network_bound root_ok (Join.below low) (prices_checked h₂)
    LowerTop.assignment.empty LowerTop.assignment.pos (LowerTop.assignment.rows _ _)
    (LowerTop.assignment.first _ _) (fun i => px (origin i)) (fun i => py (origin i))
    (score_range h₂) row_score (tests h₁ h₂ h₃) pos _ ?_
  intro p hp
  obtain ⟨⟨T,U⟩,mem,rfl⟩ := mem_map.mp hp
  obtain ⟨ht,hu⟩ := mem_product.mp mem
  change nodes T = a ∧ nodes U.mirror = b
  rw [nodes_mirror]
  exact ⟨(mem_filter.mp ht).2,(mem_filter.mp hu).2⟩

/-- info: 'PaperLower.proposition14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposition14

end
end PaperLower
