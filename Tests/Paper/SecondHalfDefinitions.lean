import Tests.Paper.FirstHalf
import Growth1324.Lower.AnalyticHalf

/-! # Section 5, the definitions for the second half of the lower bound, and (39), (eq:charges)

Each definition follows the page and uses its symbol. The theorems after it identify the defined
object with the one in the library. A pair (T,U) of the page is stored there as `(T,U.mirror)`,
since the library keeps the second forest reflected. The star of the page is `Forest.mirror`. -/
namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind Domino.Checker.Direct.Cuts
open Finset
noncomputable section

/-! ### The reference weight -/

/-- The child forests H_v of the vertices v of F, in preorder. -/
def childForests : Forest → List Forest
  | .nil => []
  | .node H G => H :: (childForests H ++ childForests G)

/-- The child forests of the roots of F. -/
def rootForests : Forest → List Forest
  | .nil => []
  | .node H G => H :: rootForests G

/-- ϖ(H), the child price of Table (tab:child). `leaf` is one vertex, `twig` a path with two
vertices, `two` consists of two single vertices. -/
def ϖ : Forest → ℝ
  | .nil => 1
  | .node H G =>
    if H = .nil then (if G = .nil then 0.7651 else if G = Eight.leaf then 0.6224 else 0.5161)
    else if H = Eight.leaf then (if G = .nil then 0.7489 else 0.5684)
    else if H = Eight.twig then 0.6471
    else if H = Eight.two then 0.6539 else 0.7265

/-- σ(F) = ∏ ϖ(H_v) over the vertices v of F, Section 5.1. -/
def σ (F : Forest) : ℝ := ((childForests F).map ϖ).prod

/-- B(T,U), the number of allowed interleavings. -/
def B₂ (T U : Forest) : ℝ := shuffles (T,U.mirror)

/-- ω(T,U) = B(T,U) σ(T*) σ(U), Section 5.1. -/
def ω (T U : Forest) : ℝ := B₂ T U * σ T.mirror * σ U

theorem ϖ_eq (H : Forest) : ϖ H = Eight.chosen.price H := by
  cases H with
  | nil => rfl
  | node H G =>
    rw [Eight.Weights.classify,Eight.prices]
    simp only [ϖ,Eight.kind]
    split_ifs <;> norm_num

theorem σ_node (H G : Forest) : σ (.node H G) = ϖ H * σ H * σ G := by
  simp only [σ,childForests,List.map_cons,List.map_append,List.prod_cons,List.prod_append,
    mul_assoc]

theorem σ_eq (F : Forest) : σ F = Eight.mass F := by
  induction F with
  | nil => rfl
  | node H G ihH ihG => rw [σ_node,ihH,ihG,ϖ_eq,Eight.mass]

theorem ω_eq (T U : Forest) : ω T U = Eight.reference (T,U.mirror) := by
  rw [ω,B₂,σ_eq,σ_eq,Eight.reference,Forest.mirror_mirror]

theorem ω_nonneg (T U : Forest) : 0 ≤ ω T U :=
  (Eight.reference_nn _).trans_eq (ω_eq T U).symm

/-! ### The rates of a forest -/

/-- E_j for 0 ≤ j ≤ |F|, Section 4.1. It consists of the earlier siblings of the vertex after
gap j, with their descendants, and E_n = F for n = |F|. -/
def gapForest (F : Forest) (j : ℕ) : Forest := (Context.gaps F ++ [F]).getD j .nil

/-- λ(E), the first label in the sequence E, `promote E`, …, Section 4.1. -/
def firstLabel (E : Forest) : Forest := Rule.Real.menu.label E

/-- r⁼_{G,i}, the rate if the forest is the label G. -/
def rEq (G : Forest) (i : ℕ) : ℝ := law.rate false G i

/-- r^>_{G,i}, the rate if the label G is reached only by promotion. -/
def rGt (G : Forest) (i : ℕ) : ℝ := law.rate true G i

/-- The rate of a gap that lies i places after the gap with the nonempty forest E. -/
def rateAfter (E : Forest) (i : ℕ) : ℝ :=
  if E = firstLabel E then rEq (firstLabel E) i else rGt (firstLabel E) i

/-- r_j(F), Section 4.1. Look for the smallest i ≤ 4 with i ≤ j and E_{j-i} ≠ ∅. -/
def rate (F : Forest) (j : ℕ) : ℝ :=
  match (List.range (min j 4 + 1)).find? (fun i ↦ decide (gapForest F (j-i) ≠ .nil)) with
  | none => β
  | some i => rateAfter (gapForest F (j-i)) i

/-- ρ(F) = ∏ r_j(F) over 0 ≤ j < |F|, Section 4.1. -/
def ρ (F : Forest) : ℝ := ∏ j ∈ range (nodes F), rate F j

theorem rateAfter_eq (E : Forest) (i : ℕ) : rateAfter E i = law.actual E i := by
  unfold rateAfter firstLabel rEq rGt Frozen.actual
  by_cases h : E ∈ Rule.Real.menu.labels
  · rw [Rule.Real.menu.exact_label h,ite_eq_left rfl]
    simp only [Menu.hidden,h,not_true_eq_false,decide_false]
  have ne : E ≠ Rule.Real.menu.label E :=
    fun e ↦ h (e ▸ (Rule.Real.menu.label_spec E).1)
  rw [ite_eq_right ne]
  simp only [Menu.hidden,h,not_false_eq_true,decide_true]

private theorem first_forest (F : Forest) : gapForest F 0 = .nil := by
  rw [gapForest,Frozen.first_gap]
  rfl

private theorem next_forest (F : Forest) {j : ℕ} (hj : j < (Frozen.visits F).length) :
    gapForest F (j+1) = (Frozen.visits F)[j] := by
  rw [gapForest,List.getD_eq_getElem?_getD,Frozen.visited F hj]
  rfl

/-- The record after the gap j holds the last nonempty forest and the distance to it. -/
private theorem record (F : Forest) (j : ℕ) (hj : j ≤ nodes F) :
    (∃ i ≤ j, gapForest F (j-i) ≠ .nil ∧ (∀ k < i, gapForest F (j-k) = .nil) ∧
      Frozen.stateAt F j = ⟨gapForest F (j-i),i⟩) ∨
    ((∀ k ≤ j, gapForest F (j-k) = .nil) ∧ (Frozen.stateAt F j).trigger = .nil) := by
  induction j with
  | zero =>
    refine Or.inr ⟨fun k _ ↦ ?_,rfl⟩
    rw [Nat.zero_sub]
    exact first_forest F
  | succ j ih =>
    have lt : j < (Frozen.visits F).length := by rw [Frozen.visits_length]; omega
    have st := Frozen.state_step F lt
    rw [← next_forest F lt] at st
    by_cases e : gapForest F (j+1) = .nil
    · rw [e,Record.next,ite_eq_left rfl] at st
      rcases ih (by omega) with ⟨i,hi,ne,first,eq⟩|⟨all,eq⟩
      · refine Or.inl ⟨i+1,by omega,?_,fun k hk ↦ ?_,?_⟩
        · rwa [Nat.add_sub_add_right]
        · cases k with
          | zero => exact e
          | succ k =>
            rw [Nat.add_sub_add_right]
            exact first k (by omega)
        · rw [st,eq,Nat.add_sub_add_right]
          rfl
      · refine Or.inr ⟨fun k hk ↦ ?_,?_⟩
        · cases k with
          | zero => exact e
          | succ k =>
            rw [Nat.add_sub_add_right]
            exact all k (by omega)
        · rw [st]
          exact eq
    · rw [Record.next,ite_eq_right e] at st
      exact Or.inl ⟨0,by omega,e,fun k hk ↦ absurd hk (Nat.not_lt_zero k),st⟩

/-- The rate of the page is the rate that the library reads from its record. -/
theorem rate_eq (F : Forest) {j : ℕ} (hj : j ≤ nodes F) : rate F j = law.rateAt F j := by
  rw [Frozen.rateAt]
  rcases record F j hj with ⟨i,hi,ne,first,eq⟩|⟨all,eq⟩
  · rw [eq]
    by_cases h : i ≤ 4
    · have f : (List.range (min j 4 + 1)).find?
          (fun i ↦ decide (gapForest F (j-i) ≠ .nil)) = some i := by
        rw [List.find?_range_eq_some]
        refine ⟨by simpa using ne,List.mem_range.mpr (by omega),fun k hk ↦ ?_⟩
        simpa using first k hk
      rw [rate,f]
      exact rateAfter_eq _ _
    · have f : (List.range (min j 4 + 1)).find?
          (fun i ↦ decide (gapForest F (j-i) ≠ .nil)) = none := by
        rw [List.find?_range_eq_none]
        intro k hk
        simpa using first k (by omega)
      rw [rate,f]
      exact (law.tail _ _ (Rule.Real.menu.label_spec _).1 i (by omega)).symm
  · have f : (List.range (min j 4 + 1)).find?
        (fun i ↦ decide (gapForest F (j-i) ≠ .nil)) = none := by
      rw [List.find?_range_eq_none]
      intro k hk
      simpa using all k (by omega)
    rw [rate,f,eq,(law.known Rule.Real.menu.empty).1,law.virtual]
    rfl

/-- ρ⁺(F) = ∏ r_j(F) over 1 ≤ j ≤ |F|, in agreement with `rhoPlus`. -/
theorem rhoPlus_eq (F : Forest) : rhoPlus F = ∏ j ∈ Icc 1 (nodes F), rate F j :=
  prod_congr rfl fun _ hj ↦ (rate_eq F (mem_Icc.mp hj).2).symm

theorem rate_pos (F : Forest) {j : ℕ} (hj : j ≤ nodes F) : 0 < rate F j :=
  (law.actual_pos _ _).trans_eq (rate_eq F hj).symm

theorem ρ_pos (F : Forest) : 0 < ρ F :=
  prod_pos fun _ hj ↦ rate_pos F (mem_range.mp hj).le

private theorem scan_sum (s : Record) (l : List Forest) :
    law.scanLog s l = ∑ j ∈ range l.length,
      Real.log (law.actual ((l.take (j+1)).foldl Record.next s).trigger
        ((l.take (j+1)).foldl Record.next s).depth) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [Frozen.scanLog,List.length_cons,sum_range_succ',ih]
    exact add_comm _ _

theorem log_ρ (F : Forest) :
    Real.log (ρ F) = law.scanLog Frozen.initial (Context.gaps F) := by
  rw [scan_sum,Context.gap_length,ρ,
    Real.log_prod fun j hj ↦ (rate_pos F (mem_range.mp hj).le).ne']
  refine sum_congr rfl fun j hj ↦ ?_
  have lt : j < nodes F := mem_range.mp hj
  have e : (Context.gaps F).take (j+1) = .nil :: (Frozen.visits F).take j := by
    rw [← List.take_append_of_le_length (l₂ := [F])
      (show j+1 ≤ (Context.gaps F).length by rw [Context.gap_length]; omega),Frozen.first_gap]
    rfl
  rw [rate_eq F lt.le,Frozen.rateAt,e]
  rfl

/-! ### The statistic -/

/-- κ(w) for a vertex w whose earlier siblings, with their descendants, form the forest E and
whose child forest is H, Section 5.1. The number d of first-child steps is `firstDepth H`. -/
def κ (E H : Forest) : ℝ :=
  if E = .nil then 0 else ∑ i ∈ range (min (firstDepth H) 4 + 1), Real.log (rateAfter E i / β)

/-- The sum of κ(w) over the roots w of F, if the forest E stands before these roots. -/
def rootSum : Forest → Forest → ℝ
  | _, .nil => 0
  | E, .node H G => κ E H + rootSum (E.join (.node H .nil)) G

/-- μ(F), the sum of c - log ϖ(H_v) + ∑ κ(w) over the vertices v of F. The inner sum runs over
the children w of v, Section 5.1. -/
def μ (c : ℝ) (F : Forest) : ℝ :=
  ((childForests F).map fun H ↦ c - Real.log (ϖ H) + rootSum .nil H).sum

theorem κ_eq (E H : Forest) : κ E H = law.charge E (firstDepth H) := by
  unfold κ
  split_ifs with e
  · rw [e,law.charge_nil]
  have g (i : ℕ) : Real.log (rateAfter E i / β) = law.bonus E i := by
    rw [rateAfter_eq,β,Real.log_div (law.actual_pos _ _).ne' law.positive.ne']
    rfl
  rw [law.depth_sum,sum_congr rfl fun i _ ↦ g i]
  refine sum_subset (range_mono (by omega)) fun d hd out ↦ law.bonus_tail E ?_
  rw [mem_range] at hd out
  omega

/-- κ ≥ 0. -/
theorem κ_nonneg (E H : Forest) : 0 ≤ κ E H :=
  (Eight.charge_nn law _ _).trans_eq (κ_eq E H).symm

theorem rootSum_nonneg (E F : Forest) : 0 ≤ rootSum E F := by
  induction F generalizing E with
  | nil => exact le_rfl
  | node H G _ ih => exact add_nonneg (κ_nonneg _ _) (ih _)

theorem rootSum_join (E F G : Forest) :
    rootSum E (F.join G) = rootSum E F + rootSum (E.join F) G := by
  induction F generalizing E with
  | nil => simp [Forest.join,rootSum]
  | node H F _ ih => simp [Forest.join,rootSum,ih,Forest.join_assoc,add_assoc]

theorem rootSum_mirror (T : Forest) : rootSum .nil T.mirror = Eight.roots law T := by
  induction T with
  | nil => rfl
  | node H G _ ih =>
    rw [Forest.mirror,rootSum_join,ih,rootSum,rootSum,κ_eq,Eight.roots,add_zero]
    exact add_comm _ _

theorem childForests_join (F G : Forest) :
    childForests (F.join G) = childForests F ++ childForests G := by
  induction F with
  | nil => rfl
  | node H F _ ih => simp only [Forest.join,childForests,ih,List.cons_append,List.append_assoc]

theorem μ_join (c : ℝ) (F G : Forest) : μ c (F.join G) = μ c F + μ c G := by
  simp only [μ,childForests_join,List.map_append,List.sum_append]

theorem μ_node (c : ℝ) (H G : Forest) :
    μ c (.node H G) = c - Real.log (ϖ H) + rootSum .nil H + (μ c H + μ c G) := by
  simp only [μ,childForests,List.map_cons,List.map_append,List.sum_cons,List.sum_append]

/-- μ(T*) is the statistic `mark` of the library. -/
theorem μ_mirror (c : ℝ) (T : Forest) : μ c T.mirror = Eight.mark law c T := by
  induction T with
  | nil => rfl
  | node H G ihH ihG =>
    rw [Forest.mirror,μ_join,μ_node,ihH,ihG,rootSum_mirror,ϖ_eq]
    change _ = c - Real.log (Eight.chosen.price H.mirror) + Eight.roots law H +
      Eight.mark law c H + Eight.mark law c G
    rw [show μ c .nil = 0 from rfl]
    ring

private theorem book_sum (E F : Forest) :
    law.book E F = rootSum E F + ((childForests F).map (rootSum .nil)).sum := by
  induction F generalizing E with
  | nil => simp [Frozen.book,rootSum,childForests]
  | node H G ihH ihG =>
    rw [Frozen.book,ihH,ihG,← κ_eq,rootSum,childForests]
    simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    ring

/-- Equation (39), (eq:charges), log ρ(F) = |F| log β + ∑ κ(w). The vertices w are the roots of F
and the children of the vertices of F. -/
theorem eq_charges (F : Forest) :
    Real.log (ρ F) = nodes F * Real.log β +
      (rootSum .nil F + ((childForests F).map (rootSum .nil)).sum) := by
  rw [log_ρ,Context.gaps,Context.trace,law.account,ite_eq_left rfl,Frozen.initial,
    law.pending_zero,add_zero,book_sum]
  rfl

/-! ### The sums over all pairs of forests -/

/-- 𝗑, the child price 0.7265 of the last row of Table (tab:child). -/
def priceX : ℝ := 0.7265

/-- ϖ_∘(H), Section 5.2, the price of an ordinary list that begins with the tree •H. -/
def ϖₒ (H : Forest) : ℝ :=
  if H = .nil then 0.5161 else if H = Eight.leaf then 0.5684
  else if H = Eight.twig then 0.6471 else if H = Eight.two then 0.6539 else priceX

/-- m_s(U) = ∏ (1 + ϖ_∘(H_i) s/𝗑) over the root trees •H_i of U, Section 5.2. -/
def mₛ (s : ℝ) (U : Forest) : ℝ :=
  ((rootForests U).map fun H ↦ 1 + ϖₒ H * (s / priceX)).prod

/-- 𝗄_s = t𝗑(1+s)/s, Section 5.2. -/
def kₛ (s t : ℝ) : ℝ := t * priceX * (1+s) / s

/-- The term tⁿ ω(T,U) 𝐗(T) M(U) of the sum A_𝐗(M), with n = |T| + |U|, Section 5.2. -/
def pairTerm (t : ℝ) (X M : Forest → ℝ) (p : Forest × Forest) : ℝ :=
  t^(nodes p.1 + nodes p.2) * ω p.1 p.2 * X p.1 * M p.2

/-- A_𝐗(M), Section 5.2. -/
def A (t : ℝ) (X M : Forest → ℝ) : ℝ := ∑' p, pairTerm t X M p

/-- 𝓕(s,t) = A(m_s), Section 5.3. -/
def 𝓕 (s t : ℝ) : ℝ := A t (fun _ ↦ 1) (mₛ s)

/-- M⁺_{a,b} of (22), (eq:mass), for an arbitrary number z. `Mplus` is the case z = 1/g. -/
def MplusAt (z : ℝ) (a b : ℕ) : ℝ :=
  z^(a+b) * ∑ T ∈ level a, ∑ U ∈ level b, B₂ T U * rhoPlus T.mirror * rhoPlus U

theorem MplusAt_z (a b : ℕ) : MplusAt z a b = Mplus a b := rfl

theorem priceX_eq : priceX = Eight.chosen.x := by
  norm_num [priceX,Eight.chosen]

theorem ϖₒ_eq (H : Forest) : ϖₒ H = Eight.chosen.basic H := by
  unfold ϖₒ Eight.Weights.basic
  split_ifs <;> norm_num [priceX,Eight.chosen]

theorem mₛ_eq (s : ℝ) (U : Forest) : mₛ s U = Eight.chosen.marker s U := by
  induction U with
  | nil => rfl
  | node H G _ ih =>
    rw [Eight.Weights.marker,Eight.Weights.factor,← ih,← ϖₒ_eq,← priceX_eq]
    simp only [mₛ,rootForests,List.map_cons,List.prod_cons]
    ring

/-- (T,U) ↦ (T,U*), the passage between the pairs of the page and those of the library. -/
def mirrorSecond : Forest × Forest ≃ Forest × Forest where
  toFun p := (p.1,p.2.mirror)
  invFun p := (p.1,p.2.mirror)
  left_inv p := by simp only [Forest.mirror_mirror]
  right_inv p := by simp only [Forest.mirror_mirror]

/-- The term of A_𝐗(M) in the notation of the library. -/
def storedTerm (t : ℝ) (X M : Forest → ℝ) (p : Pair) : ℝ :=
  t^Motif.size p * Eight.reference p * X p.1 * M p.2.mirror

theorem pairTerm_eq (t : ℝ) (X M : Forest → ℝ) :
    pairTerm t X M = storedTerm t X M ∘ mirrorSecond := by
  funext p
  simp only [pairTerm,storedTerm,mirrorSecond,Function.comp_apply,Equiv.coe_fn_mk,Motif.size,
    nodes_mirror,Forest.mirror_mirror,ω_eq]

theorem hasSum_pairs {t a : ℝ} {X M : Forest → ℝ} :
    HasSum (pairTerm t X M) a ↔ HasSum (storedTerm t X M) a := by
  rw [pairTerm_eq]
  exact mirrorSecond.hasSum_iff

theorem summable_pairs {t : ℝ} {X M : Forest → ℝ} :
    Summable (pairTerm t X M) ↔ Summable (storedTerm t X M) := by
  rw [pairTerm_eq]
  exact mirrorSecond.summable_iff

theorem A_eq (t : ℝ) (X M : Forest → ℝ) : A t X M = ∑' p, storedTerm t X M p := by
  rw [A,pairTerm_eq]
  exact mirrorSecond.tsum_eq (storedTerm t X M)

theorem storedTerm_marker (s t : ℝ) :
    storedTerm t (fun _ ↦ 1) (mₛ s) = fun p ↦ Eight.term p s t := by
  funext p
  simp only [storedTerm,Eight.term,mul_one,mₛ_eq]

/-- 𝓕 is the series that the library calls `localValue`. -/
theorem 𝓕_eq (s t : ℝ) : 𝓕 s t = Eight.localValue s t := by
  rw [𝓕,A_eq,storedTerm_marker]
  rfl

/-- info: 'PaperLower.ω_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ω_eq
/-- info: 'PaperLower.rate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rate_eq
/-- info: 'PaperLower.eq_charges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_charges
/-- info: 'PaperLower.μ_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms μ_mirror
/-- info: 'PaperLower.mₛ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mₛ_eq
/-- info: 'PaperLower.hasSum_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasSum_pairs

end
end PaperLower
