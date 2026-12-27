import Tests.Paper.DataRows

/-! # The signed bill and ordinary increments at the last gap -/

namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind
open Domino.Checker Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Domino.Motif.Bind.Ticks.Real (ps seed)
open Domino.Motif.Bind.Ticks.Full (sheet)
noncomputable section

open Finset Predictor

abbrev MenuLaw := Frozen Rule.Real.menu

def weights (d : Rep → ℚ) (j : Option PaidRow) : ℝ := d (origin j)

abbrev book (d : Rep → ℚ) (t : MenuLaw) (G : Forest) :=
  LowerTop.assignment.process (weights d) root_ok t G

theorem empty_coefficient : 1 + coefficient Join.grid root8 [] = χ := by
  have no : Jump.jumps [] = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have h := Jump.bounds hi
    exact Nat.not_lt_zero _ (h.1.trans_le h.2.1)
  have eq := Jump.untie root_ok whole_nil whole_nil.1
  simp only [Jump.strict,no,sum_empty,add_zero] at eq
  rw [coefficient,Jump.empty_retained,χ,← grid_rate]
  have pos := (Jump.positive root_ok).2
  have e : joint (rate Join.grid) [] [] / den Join.grid root8 =
      joint (rate Join.grid) [] [] - 1 := by
    rw [div_eq_iff pos.ne']
    linarith only [eq,den_eq root_ok]
  rw [e]
  ring

open Assembly

private theorem seed_budget_eq {l : List (Code × Mark)} {S lo hi : ℕ}
    (s : Copy.Sheet S lo hi (sourceCodes l)) (z₀ : Fin (sourceCodes l).length) :
    tick (budgetOf s z₀ none) =
      ((l.get (home (sourceOf s z₀ none))).2.budget : ℝ) / 10^16 := by
  rw [tick,budgetOf,Int.cast_natCast]
  rfl

theorem seed_amount (d : Rep → ℚ) :
    1 + coefficient Join.grid root8 [] + LowerTop.assignment.start (weights d) = aEmpty d := by
  rw [empty_coefficient,Assignment.start]
  have e : LowerTop.prices.budget LowerTop.assignment.seed = B (origin none) := by
    have b : LowerTop.prices.budget LowerTop.assignment.seed =
        tick (budgetOf sheet seed none) := rfl
    rw [b]
    unfold B origin
    dsimp only [PaidRow]
    exact seed_budget_eq (l := ps) sheet seed
  simp only [Jump.Prices.atom,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,e]
  rfl

theorem end_gap (G : Forest) :
    (Context.gaps G ++ [G])[nodes G]? = some G := by
  rw [List.getElem?_append_right (by rw [Context.gap_length]),Context.gap_length,Nat.sub_self]
  rfl

variable {d : Rep → ℚ} {t : MenuLaw} {c : Chain t} {G : Forest}

theorem ordinary_last (d : Rep → ℚ) (t : MenuLaw) {i : ℕ} (hi : i < nodes G) :
    (book d t G).Q i (nodes G) = o G i := by
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hi))
  have w := Context.gap_width (end_gap G)
  have l := Context.code_length G
  rw [en] at hi w l
  change Frozen.ordinary (Context.code G) (rate Join.grid) (den Join.grid root8) i (nodes G) = _
  rw [o,en,Assignment.ordinary_eq _ _ _ (Nat.le_of_lt_succ hi) (by omega),w,
    ite_eq_left (by omega : n+1-(n+1) ≤ i)]
  simp only [Nat.succ.injEq]
  have eq := empty_coefficient
  unfold coefficient at eq
  rw [eq,grid_rate,grid_den]

theorem marked_interval (d : Rep → ℚ) (t : MenuLaw) {i j : ℕ}
    (lo : i < j) (hi : j ≤ nodes G) :
    (book d t G).M i j = barNu d (part (Context.code G) i j) := by
  simp only [book,Assignment.process,Frozen.driver,ite_eq_left lo,
    Assignment.block _ (hi.trans_eq (Context.code_length G).symm),grid_rate,grid_den]
  rfl

theorem bill_last (d : Rep → ℚ) (t : MenuLaw) {i : ℕ} (hi : i < nodes G) :
    (book d t G).bill i (nodes G) = bill d G i := by
  let D := book d t G
  have e : (∑ k ∈ range (nodes G), D.M i k * D.Q k (nodes G)) =
      ∑ k ∈ Ioo i (nodes G), D.M i k * D.Q k (nodes G) := by
    symm
    apply sum_subset (fun k hk => mem_range.mpr (mem_Ioo.mp hk).2)
    intro k hk h
    have le : k ≤ i := le_of_not_gt fun l => h (mem_Ioo.mpr ⟨l,mem_range.mp hk⟩)
    rw [D.strict i k le,zero_mul]
  rw [Driver.bill,marked_interval d t hi le_rfl,e,bill]
  refine congrArg (fun x => barNu d (part (Context.code G) i (nodes G)) - x) ?_
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨l,r⟩ := mem_Ioo.mp hk
  exact congrArg₂ (· * ·) (marked_interval d t l r.le) (ordinary_last d t r)

theorem combined_last (d : Rep → ℚ) (t : MenuLaw) {i : ℕ} (hi : i < nodes G) :
    (book d t G).combined i (nodes G) = o G i + bill d G i := by
  rw [Driver.combined,ordinary_last d t hi,bill_last d t hi]

theorem charge_nonneg (L : Ledger LowerTop.assignment (weights d) Join.grid root8 c)
    {i : ℕ} (hi : i < nodes G) : 0 ≤ o G i + bill d G i := by
  rw [← combined_last d t hi]
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hi))
  rw [en]
  exact L.nonnegative root_ok (by omega) (by omega)

theorem size_pos (h : G ≠ .nil) : 0 < nodes G := by
  cases G with
  | nil => exact (h rfl).elim
  | node => exact Nat.succ_pos _

theorem third (L : Ledger LowerTop.assignment (weights d) Join.grid root8 c) : G3 d :=
  fun _ h => charge_nonneg L (size_pos h.1.2)

theorem amounts_last (L : Ledger LowerTop.assignment (weights d) Join.grid root8 c)
    {i : ℕ} (hi : i < nodes G) :
    let v := Ledger.amounts LowerTop.assignment (weights d) Join.grid root8 c G (nodes G-i)
    v.1 ≤ o G i ∧ v.2 ≤ o G i + bill d G i := by
  rw [← combined_last d t hi,← ordinary_last d t hi]
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hi))
  have gap := end_gap G
  rw [en] at gap ⊢
  exact L.available root_ok gap (.refl G) (by omega) (by omega) (by omega)

/-- The pass is zero up to the first position of the child block. -/
private theorem prefix_zero {U H : ℕ → ℝ} {n : ℕ}
    (P : LocalPass LowerTop.assignment (weights d) Join.grid root8 c U H G n)
    (sz : nodes G ≤ n) {i : ℕ} (hi : i ≤ n - nodes G) (lt : i < n) : P.V i = 0 := by
  induction i with
  | zero => exact P.zero
  | succ i ih =>
    have e := P.test i (by omega)
    dsimp only at e
    rw [ite_eq_right (by omega : ¬ n-i ≤ nodes G)] at e
    have b := P.pass i (by omega)
    rw [ih (by omega) (by omega),le_antisymm e.1.2 e.1.1,le_antisymm e.2.2 e.2.1,
      zero_div,zero_mul,zero_add,zero_add] at b
    exact le_antisymm b (P.nn _ lt)

/-- Remove left padding and replace the stored ceilings by the exact
maxima. At index zero the dividend is zero, so no comparison is needed. -/
theorem value_of_pass (L : Ledger LowerTop.assignment (weights d) Join.grid root8 c)
    {U H W : ℕ → ℝ} {n : ℕ}
    (P : LocalPass LowerTop.assignment (weights d) Join.grid root8 c U H G n)
    (ne : G ≠ .nil) (sz : nodes G ≤ n)
    (pos : ∀ i < n, 0 < W i) (cmp : ∀ i < n, 0 < i → W i ≤ U i)
    (nn : ∀ i < n, 0 ≤ H i) :
    IsValue d G (fun i => W (n - nodes G + i)) (fun i => H (n - nodes G + i))
      (max (P.V n) 0) := by
  let b := n - nodes G
  have sz' : b + nodes G = n := Nat.sub_add_cancel sz
  have start : P.V b = 0 := prefix_zero P sz le_rfl (by have := size_pos ne; omega)
  refine ⟨fun i => max (P.V (b+i)) 0,by simp only [Nat.add_zero,start,max_self],
    by simp only [sz'],fun _ _ => le_max_right _ _,?_⟩
  intro i hi
  have li : b+i < n := by omega
  have hp := pos _ li
  have hn := nn _ li
  refine ⟨hp,hn,?_⟩
  change max (P.V (b+i+1)) 0 ≤ max (P.V (b+i)) 0 / W (b+i) +
    (o G i + bill d G i) + o G i * H (b+i)
  have bound := P.test _ li
  dsimp only at bound
  rw [show n-(b+i) = nodes G-i by omega,ite_eq_left (Nat.sub_le _ _)] at bound
  have costs := amounts_last L hi
  have ss := bound.1.2.trans costs.1
  have ii := bound.2.2.trans costs.2
  have div : P.V (b+i) / U (b+i) ≤ max (P.V (b+i)) 0 / W (b+i) := by
    rw [max_eq_left (P.nn _ li)]
    by_cases z0 : b+i = 0
    · rw [z0,P.zero,zero_div,zero_div]
    exact div_le_div_of_nonneg_left (P.nn _ li) hp (cmp _ li (Nat.pos_of_ne_zero z0))
  refine max_le ((P.pass _ li).trans (add_le_add (add_le_add div ii)
    (mul_le_mul_of_nonneg_right ss hn))) ?_
  exact add_nonneg (add_nonneg (div_nonneg (le_max_right _ _) hp.le) (bound.2.1.trans ii))
    (mul_nonneg (bound.1.1.trans ss) hn)

end
end PaperLower
