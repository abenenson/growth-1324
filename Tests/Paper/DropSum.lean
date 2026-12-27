import Tests.Paper.FirstHalf
import Tests.Paper.MarkWords
import Growth1324.Lower.Finite.Blocks.Colors.OneSidedSamples

/-! # The sum K_t with discarded marks

Section 4.3, Lemma 18. -/

namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Finset
noncomputable section

/-! The lists of the data stay closed, since their lengths would otherwise be computed. -/
attribute [local irreducible] Domino.Motif.Bind.Ticks.Real.ps Domino.Motif.Bind.Ticks.Full.sheet

/-! ### The sum of the page -/

/-- p_𝔞 · p_𝔠. -/
def dotRep (𝔞 𝔠 : Rep) : ℝ := px 𝔞 * px 𝔠 + py 𝔞 * py 𝔠

/-- The weight of the marks that are kept. It is zero if the two sides keep different numbers of marks. Otherwise the
marks are matched in opposite order, and each pair has the factor e^{p·p'}. The marks have the numbers 0, …, l-1, so k is
matched with l-1-k. -/
def keptWeight (w w' : List Rep) : ℝ :=
  if w.length = w'.length then ∏ k ∈ range w.length,
    Real.exp (dotRep (w.getD k (origin none)) (w'.getD (w.length-1-k) (origin none)))
  else 0

/-- Any marks may be discarded at the price σ each. The sum is over all subsets of the positions of u, and w consists of
the marks that remain. -/
def discard (σ : ℝ) (u : List Rep) (G : List Rep → ℝ) : ℝ :=
  (u.sublists'.map fun w ↦ σ^(u.length - w.length) * G w).sum

/-- The sum over all choices of discarded marks on both sides. -/
def matchSum (σ : ℝ) (u v : List Rep) : ℝ := discard σ u fun w ↦ discard σ v fun w' ↦ keptWeight w w'

/-- The sum of Lemma 18 for the concatenations of the lists L and L', where σ = tδ₀ is the price of a discarded mark.
Only blocks within the pieces are admitted, and each piece has its own factor R. The sum over the words of a piece is the
sum over its consecutive blocks and their representatives, with the weight R ∏ ν = ref. -/
def dropSum (σ : ℝ) (L L' : List Forest) : ℝ :=
  ∑ Ξ ∈ listWords L, ∑ Ξ' ∈ listWords L',
    listRef L Ξ * listRef L' Ξ' * matchSum σ (listMarks Ξ) (listMarks Ξ')

/-! ### The same sum in the library -/

theorem offered_eq {ι : Type} (σ : ℝ) (u : List ι) (G : List ι → ℝ) :
    Jump.offered σ u G = (u.sublists'.map fun w ↦ σ^(u.length - w.length) * G w).sum := by
  induction u generalizing G with
  | nil => simp [Jump.offered]
  | cons i u ih =>
    rw [Jump.offered,ih,List.sublists'_cons,List.map_append,List.sum_append,List.map_map,← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun w hw ↦ ?_)
    have le : w.length ≤ u.length := (List.mem_sublists'.mp hw).length_le
    change σ^(u.length-w.length) * (σ * G w + G (i :: w)) =
      σ^(u.length+1-w.length) * G w + σ^(u.length+1-(w.length+1)) * G (i :: w)
    rw [show u.length+1-w.length = u.length-w.length+1 by omega,Nat.add_sub_add_right,pow_succ]
    ring

private theorem discard_map (σ : ℝ) (u : List (Option PaidRow)) (G : List Rep → ℝ) :
    discard σ (u.map origin) G = Jump.offered σ u (fun w ↦ G (w.map origin)) := by
  rw [offered_eq,discard,List.sublists'_map,List.map_map]
  simp only [List.length_map,Function.comp_def]

theorem sync_unequal {ι : Type} (P : Jump.Prices ι) (u v : List ι) (h : u.length ≠ v.length) :
    Jump.sync P u v = 0 := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact absurd rfl h
    | cons j v => rfl
  | cons i u ih =>
    cases v with
    | nil => rfl
    | cons j v =>
      rw [Jump.sync,ih v (fun e ↦ h (congrArg (· + 1) e)),mul_zero]

private theorem mark_at (u : List (Option PaidRow)) {k : ℕ} (hk : k < u.length) :
    (u.map origin).getD k (origin none) = origin u[k] := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hk]
  rfl

private theorem duel_eq (u v : List (Option PaidRow)) :
    keptWeight (u.map origin) (v.map origin) = Jump.duel Bind.LowerTop.prices u v := by
  rw [keptWeight,List.length_map,List.length_map]
  split_ifs with h
  · rw [Jump.duel_score _ _ _ h,Real.exp_sum]
    refine prod_congr rfl fun k hk ↦ congrArg Real.exp ?_
    have a : k < u.length := mem_range.mp hk
    have b : u.length-1-k < v.length := by omega
    rw [mark_at u a,mark_at v b,Jump.scoreAt,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b]
    exact (row_score _ _).symm
  · refine (sync_unequal _ _ _ ?_).symm
    rwa [List.length_reverse]

theorem matchSum_eq (σ : ℝ) (u v : List (Option PaidRow)) :
    matchSum σ (u.map origin) (v.map origin) = Jump.markValue Bind.LowerTop.prices σ u v := by
  rw [matchSum,discard_map,Jump.markValue]
  refine congrArg (Jump.offered σ u) (funext fun w ↦ ?_)
  rw [discard_map]
  exact congrArg (Jump.offered σ v) (funext fun w' ↦ duel_eq w w')

/-- The library reads both lists from the last forest to the first. -/
theorem dropSum_eq (σ : ℝ) (L L' : List Forest) :
    dropSum σ L L' = Column.priced Bind.LowerTop.prices rowMass z g₀ σ L.reverse L'.reverse := by
  have inner (Ξ : List (List Mark)) : ∑ Ξ' ∈ listWords L',
      listRef L Ξ * listRef L' Ξ' * matchSum σ (listMarks Ξ) (listMarks Ξ') =
        listRef L Ξ * Jump.tally rowMass z g₀ L'.reverse
          (fun v ↦ matchSum σ (listMarks Ξ) (v.map origin)) := by
    rw [← list_sum L' (fun w ↦ matchSum σ (listMarks Ξ) w),mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [dropSum,sum_congr rfl fun Ξ _ ↦ inner Ξ,
    list_sum L (fun w ↦ Jump.tally rowMass z g₀ L'.reverse (fun v ↦ matchSum σ w (v.map origin))),
    ← Jump.labels_eq]
  exact congrArg _ (funext fun u ↦ congrArg _ (funext fun v ↦ matchSum_eq σ u v))

/-! ### Lemma 18 -/

/-- The masses of the library are built by the rules of Section 4.3. -/
theorem mass_rows (p : Code) :
    Bind.LowerTop.prices.Row (Cuts.rate Join.grid) (den Join.grid Bind.root8) p (rowMass p) := by
  have e : rowMass p = Bind.LowerTop.assignment.table (Cuts.rate Join.grid) (den Join.grid Bind.root8) p := by
    rw [rate_z,den_value]
    rfl
  rw [e]
  exact Bind.LowerTop.assignment.rows _ _ p

theorem dropSum_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (L L' : List Forest) :
    0 ≤ dropSum σ L L' := by
  have h := Column.priced_nn Bind.root_ok mass_rows hσ L.reverse L'.reverse
  rw [rate_z,den_value] at h
  rwa [dropSum_eq]

/-- The concatenation of a list of forests. -/
def joinAll (L : List Forest) : Forest := L.foldr Forest.join .nil

private theorem combine_snoc (l : List Forest) (F : Forest) :
    Jump.combine (l ++ [F]) = F.join (Jump.combine l) := by
  induction l with
  | nil => exact (Forest.join_nil F).symm
  | cons a l ih =>
    exact (congrArg (Forest.join · a) ih).trans (Forest.join_assoc F (Jump.combine l) a)

theorem combine_reverse (L : List Forest) : Jump.combine L.reverse = joinAll L := by
  induction L with
  | nil => rfl
  | cons F L ih =>
    rw [List.reverse_cons,combine_snoc,ih]
    rfl

/-- **Lemma 18**: there is a δ₀ > 0 with K_t(F,F') ≤ (1+t)^{|F|+|F'|} J(F,F') for all t > 0, where F and F' are given as
concatenations of forests and K_t admits only blocks within these pieces. For a single forest the list has one member. -/
theorem drop (h₂ : L2) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ t : ℝ, 0 < t → ∀ L L' : List Forest,
    dropSum (t*δ₀) L L' ≤ (1+t)^(nodes (joinAll L) + nodes (joinAll L')) * J₂ (joinAll L) (joinAll L') := by
  obtain ⟨δ,pos,h⟩ := Jump.both_paid Bind.root_ok (prices_checked h₂)
    Bind.LowerTop.assignment.empty Bind.LowerTop.assignment.pos
  refine ⟨δ,pos,fun t ht L L' ↦ ?_⟩
  have le := h rowMass rowMass mass_rows mass_rows t ht.le L.reverse L'.reverse
  rw [rate_z,den_value,combine_reverse,combine_reverse] at le
  rw [dropSum_eq,J₂_eq]
  exact le

/-- info: 'PaperLower.dropSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dropSum_eq
/-- info: 'PaperLower.drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms drop

end
end PaperLower
