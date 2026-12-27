import Tests.Paper.Potential
import Tests.Paper.Credit
import Tests.Paper.MarkCount

/-! # The marks of two bundles, blanks and the window

Section 4.6, "Two independent sides", "Blanks", "The window" and the first inequality in "The exponential mean", which
compares K(𝔵,𝔶) with a conditional mean. -/

namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Domino.Reverse (Words)
open Finset
noncomputable section

attribute [local irreducible] Domino.Motif.Bind.Ticks.Real.ps Domino.Motif.Bind.Ticks.Full.sheet

variable {a b m : ℕ}

/-! ### The random words for a list of forests -/

/-- The numbers s_j of Section 4.5 for the gaps of every forest. -/
def Sites (s : Forest → ℕ → ℝ) : Prop := ∀ F, ∀ j ≤ nodes F, IsSite F (s F) j

theorem exists_sites (h₁ : L1) (h₂ : L2) (h₃ : L3) : ∃ s, Sites s :=
  ⟨fun F ↦ (exists_site h₁ h₂ h₃ F).choose,fun F ↦ (exists_site h₁ h₂ h₃ F).choose_spec⟩

/-- The probability of the words Ξ, one for each forest of the list, for independent draws. -/
def listProb (s : Forest → ℕ → ℝ) : List Forest → List (List Mark) → ℝ
  | F :: L, ξ :: Ξ => wordProb F (s F) (nodes F) ξ * listProb s L Ξ
  | _, _ => 1

/-- The total charge of the words Ξ. -/
def listΦ (s : Forest → ℕ → ℝ) : List Forest → List (List Mark) → ℝ
  | F :: L, ξ :: Ξ => Φ (s F) (nodes F) ξ + listΦ s L Ξ
  | _, _ => 0

private theorem mem_cons {F : Forest} {L : List Forest} {Ξ : List (List Mark)}
    (h : Ξ ∈ listWords (F :: L)) : ∃ ξ ∈ words (nodes F), ∃ Z ∈ listWords L, Ξ = ξ :: Z := by
  rw [listWords] at h
  obtain ⟨⟨ξ,Z⟩,mem,rfl⟩ := mem_image.mp h
  exact ⟨ξ,(mem_product.mp mem).1,Z,(mem_product.mp mem).2,rfl⟩

private theorem cons_mem {F : Forest} {L : List Forest} {ξ : List Mark} {Ξ : List (List Mark)}
    (h : ξ ∈ words (nodes F)) (h' : Ξ ∈ listWords L) : ξ :: Ξ ∈ listWords (F :: L) := by
  rw [listWords]
  exact mem_image.mpr ⟨(ξ,Ξ),mem_product.mpr ⟨h,h'⟩,rfl⟩

private theorem mem_nil {Ξ : List (List Mark)} (h : Ξ ∈ listWords []) : Ξ = [] := by
  rw [listWords] at h
  exact mem_singleton.mp h

variable {s : Forest → ℕ → ℝ}

theorem listProb_nonneg (hs : Sites s) (L : List Forest) {Ξ : List (List Mark)}
    (h : Ξ ∈ listWords L) : 0 ≤ listProb s L Ξ := by
  induction L generalizing Ξ with
  | nil =>
    obtain rfl := mem_nil h
    exact zero_le_one
  | cons F L ih =>
    obtain ⟨ξ,hξ,Z,hZ,rfl⟩ := mem_cons h
    exact mul_nonneg (wordProb_nonneg (hs F) le_rfl (mem_words.mp hξ)) (ih hZ)

theorem listProb_sum (hs : Sites s) (L : List Forest) : ∑ Ξ ∈ listWords L, listProb s L Ξ = 1 := by
  induction L with
  | nil =>
    rw [listWords,sum_singleton]
    rfl
  | cons F L ih =>
    rw [listWords_sum]
    change ∑ ξ ∈ words (nodes F), ∑ Ξ ∈ listWords L,
      wordProb F (s F) (nodes F) ξ * listProb s L Ξ = 1
    simp only [← mul_sum,ih,mul_one]
    exact wordProb_sum (hs F) le_rfl

private theorem listRef_nonneg (L : List Forest) {Ξ : List (List Mark)} (h : Ξ ∈ listWords L) :
    0 ≤ listRef L Ξ := by
  induction L generalizing Ξ with
  | nil =>
    obtain rfl := mem_nil h
    exact zero_le_one
  | cons F L ih =>
    obtain ⟨ξ,hξ,Z,hZ,rfl⟩ := mem_cons h
    exact mul_nonneg (ref_nonneg F le_rfl (mem_words.mp hξ)) (ih hZ)

/-- Equation (34), multiplied over all forests of a list. -/
theorem list_credit (hs : Sites s) (L : List Forest) {Ξ : List (List Mark)} (h : Ξ ∈ listWords L) :
    listProb s L Ξ * Real.exp ((L.map credit).sum - listΦ s L Ξ) ≤ listRef L Ξ := by
  induction L generalizing Ξ with
  | nil =>
    obtain rfl := mem_nil h
    change 1 * Real.exp (0-0) ≤ 1
    rw [sub_zero,Real.exp_zero,one_mul]
  | cons F L ih =>
    obtain ⟨ξ,hξ,Z,hZ,rfl⟩ := mem_cons h
    rw [List.map_cons,List.sum_cons]
    change wordProb F (s F) (nodes F) ξ * listProb s L Z * Real.exp (credit F + (L.map credit).sum -
      (Φ (s F) (nodes F) ξ + listΦ s L Z)) ≤ ref F (nodes F) ξ * listRef L Z
    rw [add_sub_add_comm,Real.exp_add,mul_mul_mul_comm]
    exact mul_le_mul (eq_credit (hs F) hξ) (ih hZ)
      (mul_nonneg (listProb_nonneg hs L hZ) (Real.exp_pos _).le)
      (ref_nonneg F le_rfl (mem_words.mp hξ))

/-! ### The number of marks -/

private theorem word_length {j : ℕ} {ξ : List Mark} (h : IsWord j ξ) : ξ.length ≤ j := by
  induction ξ generalizing j with
  | nil => exact Nat.zero_le _
  | cons x ξ ih =>
    obtain ⟨i,𝔞⟩ := x
    obtain ⟨ij,h⟩ := List.isChain_cons_cons.mp h
    have le : ξ.length ≤ i := ih h
    rw [List.length_cons]
    omega

/-- A list of forests has at most as many marks as vertices. -/
theorem listMarks_length (L : List Forest) {Ξ : List (List Mark)} (h : Ξ ∈ listWords L) :
    (listMarks Ξ).length ≤ (L.map nodes).sum := by
  induction L generalizing Ξ with
  | nil =>
    obtain rfl := mem_nil h
    exact le_rfl
  | cons F L ih =>
    obtain ⟨ξ,hξ,Z,hZ,rfl⟩ := mem_cons h
    rw [listMarks_cons,List.length_append,List.length_map,List.map_cons,List.sum_cons]
    have first := word_length (mem_words.mp hξ)
    have rest := ih hZ
    omega

private theorem exists_word (hs : Sites s) (F : Forest) {j : ℕ} (hj : j ≤ nodes F) :
    ∃ ξ ∈ words j, 0 < wordProb F (s F) j ξ := by
  by_contra! no
  have le := sum_nonpos no
  rw [wordProb_sum (hs F) hj] at le
  exact one_pos.not_ge le

/-- The block of the last vertex of a nonempty forest has a positive measure. So the first draw produces a mark with
positive probability. -/
theorem first_draw (hs : Sites s) (F : Forest) (hF : 0 < nodes F) :
    ∃ 𝔞, 0 < drawProb F (s F) (nodes F) (nodes F - 1) 𝔞 := by
  obtain ⟨r,hr⟩ := Bind.LowerTop.assignment.first z g₀
  have code : part (Context.code F) (nodes F - 1) (nodes F) = [1] := by
    have e := Domino.Motif.Frozen.last_code (Context.code F) (Context.code_whole F)
      (by rwa [Context.code_length])
    rwa [Jump.suffix,Context.code_length] at e
  have pos : 0 < ν F (nodes F - 1) (nodes F) (origin r) := by
    rw [ν_table F le_rfl (Nat.sub_le _ _),code]
    exact lt_of_lt_of_le hr (single_le_sum (f := rowMass [1])
      (fun i _ ↦ (mass_rows [1]).nn Bind.root_ok i) (mem_filter.mpr ⟨mem_univ r,rfl⟩))
  exact ⟨origin r,div_pos (mul_pos (Z_pos F (Nat.sub_le _ _)) (mul_pos pos (Real.exp_pos _)))
    (drawTotal_pos (hs F) le_rfl)⟩

private theorem live_word (hs : Sites s) (F : Forest) :
    ∃ ξ ∈ words (nodes F), 0 < wordProb F (s F) (nodes F) ξ ∧ (0 < nodes F → 0 < ξ.length) := by
  rcases Nat.eq_zero_or_pos (nodes F) with zero | pos
  · obtain ⟨ξ,mem,h⟩ := exists_word hs F le_rfl
    exact ⟨ξ,mem,h,fun h ↦ absurd zero h.ne'⟩
  · obtain ⟨𝔞,h𝔞⟩ := first_draw hs F pos
    obtain ⟨ξ,mem,h⟩ := exists_word hs F (Nat.sub_le (nodes F) 1)
    refine ⟨(nodes F - 1,𝔞) :: ξ,mem_words.mpr ?_,mul_pos h𝔞 h,fun _ ↦ Nat.succ_pos _⟩
    exact List.isChain_cons_cons.mpr ⟨Nat.sub_lt pos one_pos,mem_words.mp mem⟩

/-! ### The words of one unit -/

/-- The two forests of a unit in the forward list. -/
def unitList (u : UnitOf a b) : List Forest := [DominoOf.U u.1,(DominoOf.T u.2).mirror]

private theorem unit_nodes (u : UnitOf a b) :
    nodes (DominoOf.U u.1) = b ∧ nodes (DominoOf.T u.2).mirror = a := by
  have h := mem_product.mp u.1.1.2
  have h' := mem_product.mp u.2.1.2
  exact ⟨(mem_filter.mp h.2).2,(nodes_mirror _).trans (mem_filter.mp h'.1).2⟩

/-- A unit together with the words of its two forests. -/
abbrev UnitWords (a b : ℕ) := Σ u : UnitOf a b, ↥(listWords (unitList u))

/-- The probability of a unit together with its words. -/
def unitProb (s : Forest → ℕ → ℝ) (o : UnitWords a b) : ℝ :=
  unitLaw o.1 * listProb s (unitList o.1) o.2.val

/-- 𝒩, the number of marks of one unit. -/
def unitCount (o : UnitWords a b) : ℕ := (listMarks o.2.val).length

private theorem unitProb_sum (hs : Sites s) (a b : ℕ) : ∑ o : UnitWords a b, unitProb s o = 1 := by
  rw [Fintype.sum_sigma,← unitLaw_sum a b]
  refine sum_congr rfl fun u _ ↦ ?_
  change ∑ Ξ : ↥(listWords (unitList u)), unitLaw u * listProb s (unitList u) Ξ.val = _
  rw [← mul_sum,sum_coe_sort (listWords (unitList u)) (listProb s (unitList u)),listProb_sum hs,
    mul_one]

private theorem unitCount_le (o : UnitWords a b) : unitCount o ≤ a+b := by
  obtain ⟨u,Ξ⟩ := o
  have h := listMarks_length (unitList u) Ξ.2
  have e := unit_nodes u
  have total : ((unitList u).map nodes).sum = b + (a + 0) := by
    change nodes (DominoOf.U u.1) + (nodes (DominoOf.T u.2).mirror + 0) = _
    rw [e.1,e.2]
  change (listMarks Ξ.val).length ≤ a+b
  omega

private theorem unit_live (hs : Sites s) (ne : (a,b) ≠ (0,0)) :
    ∃ o : UnitWords a b, 0 < unitProb s o ∧ 0 < unitCount o := by
  have some : Nonempty (UnitOf a b) := by
    by_contra no
    have empty := not_nonempty_iff.mp no
    have h := unitLaw_sum a b
    rw [univ_eq_empty,sum_empty] at h
    exact zero_ne_one h
  obtain ⟨u⟩ := some
  obtain ⟨ξ,hξ,pos,len⟩ := live_word hs (DominoOf.U u.1)
  obtain ⟨ζ,hζ,pos',len'⟩ := live_word hs (DominoOf.T u.2).mirror
  have last : ([] : List (List Mark)) ∈ listWords [] := by
    rw [listWords]
    exact mem_singleton_self _
  refine ⟨⟨u,⟨[ξ,ζ],cons_mem hξ (cons_mem hζ last)⟩⟩,?_,?_⟩
  · exact mul_pos (unitLaw_pos u) (mul_pos pos (mul_pos pos' one_pos))
  · change 0 < (listMarks [ξ,ζ]).length
    rw [listMarks_cons,listMarks_cons,List.length_append,List.length_append,List.length_map,
      List.length_map]
    have e := unit_nodes u
    rw [e.1] at len
    rw [e.2] at len'
    have total : 0 < a ∨ 0 < b := by
      by_contra! no
      exact ne (Prod.ext (show a = 0 by omega) (show b = 0 by omega))
    rcases total with h | h
    · have := len' h
      omega
    · have := len h
      omega

/-- The law of the marks of one unit. A unit has at most k₀ = a+b marks, and their mean number is positive. -/
def unitWords (s : Forest → ℕ → ℝ) (hs : Sites s) (ne : (a,b) ≠ (0,0)) : Words (UnitWords a b) where
  p := unitProb s
  nn o := mul_nonneg (unitLaw_pos o.1).le (listProb_nonneg hs _ o.2.2)
  total := unitProb_sum hs a b
  len := unitCount
  cap := a+b
  bound := unitCount_le
  positive := by
    obtain ⟨o,pos,len⟩ := unit_live hs ne
    exact sum_pos' (fun o _ ↦ mul_nonneg
      (mul_nonneg (unitLaw_pos o.1).le (listProb_nonneg hs _ o.2.2)) (Nat.cast_nonneg _))
      ⟨o,mem_univ o,mul_pos pos (Nat.cast_pos.mpr len)⟩

/-- 𝒩̄ = E 𝒩, the mean number of marks of one unit. -/
def meanCount (s : Forest → ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ o : UnitWords a b, unitProb s o * (unitCount o : ℝ)

theorem meanCount_pos (hs : Sites s) (ne : (a,b) ≠ (0,0)) : 0 < meanCount s a b :=
  (unitWords s hs ne).positive

/-- P(𝒥=i) = P(𝒩>i)/𝒩̄, the law of the number of blanks. -/
def blankLaw (s : Forest → ℕ → ℝ) (a b i : ℕ) : ℝ :=
  (∑ o : UnitWords a b, unitProb s o * (if i < unitCount o then 1 else 0)) / meanCount s a b

theorem blankLaw_nonneg (hs : Sites s) (ne : (a,b) ≠ (0,0)) (i : ℕ) : 0 ≤ blankLaw s a b i :=
  (unitWords s hs ne).delay_nonneg i

/-- The probabilities for the number of blanks, 0 ≤ i < k₀, add up to 1. -/
theorem blankLaw_sum (hs : Sites s) (ne : (a,b) ≠ (0,0)) :
    ∑ i ∈ range (a+b), blankLaw s a b i = 1 := (unitWords s hs ne).delay_total

/-! ### The window -/

/-- k, the largest integer with k₀ + k + w ≤ m𝒩̄, where w = m^{2/3}. -/
def windowSize (s : Forest → ℕ → ℝ) (a b m : ℕ) : ℕ :=
  ⌊m * meanCount s a b - (m:ℝ)^(2/3:ℝ) - ((a+b : ℕ):ℝ)⌋₊

theorem windowSize_spec (s : Forest → ℕ → ℝ) (a b m : ℕ)
    (large : ((a+b : ℕ):ℝ) + (m:ℝ)^(2/3:ℝ) ≤ m * meanCount s a b) (k : ℕ) :
    ((a+b : ℕ):ℝ) + k + (m:ℝ)^(2/3:ℝ) ≤ m * meanCount s a b ↔ k ≤ windowSize s a b m := by
  rw [windowSize,Nat.le_floor_iff (by linarith only [large])]
  constructor <;> intro h <;> linarith only [h]

/-- The mark at the position n on one side, if there is one. The positions have the numbers 0, 1, … in the order of the
draws, and J blanks stand in front of the marks w. -/
def markAt (J : ℕ) (w : List Rep) (n : ℕ) : Option Rep := if n < J then none else w[n-J]?

/-- p·p' if there is a mark at both positions, and 0 otherwise. -/
def dotAt : Option Rep → Option Rep → ℝ
  | some 𝔞, some 𝔠 => dotRep 𝔞 𝔠
  | _, _ => 0

/-- 𝒮, the sum of p·p' over the pairs of remaining marks. The window consists of the positions k₀, …, k₀+k-1. For
i = 1, …, k its i-th position is matched with the (k+1-i)-th position on the other side. In the sum i starts at 0. -/
def windowSum (k₀ k J J' : ℕ) (w w' : List Rep) : ℝ :=
  ∑ i ∈ range k, dotAt (markAt J w (k₀+i)) (markAt J' w' (k₀+(k-1-i)))

/-- N₋, the sum of the numbers 2|𝒩_tot-k|+2k₀ for the two sides. -/
def lossBound (k₀ k : ℕ) (w w' : List Rep) : ℝ :=
  (2 * |(w.length:ℝ)-k| + 2*k₀) + (2 * |(w'.length:ℝ)-k| + 2*k₀)

private def repPrices : Jump.Prices Rep where
  code _ := Context.code .nil
  budget _ := 0
  score := dotRep
  complete _ := Context.code_whole .nil
  nn _ := le_rfl

private theorem kept_duel (w w' : List Rep) : keptWeight w w' = Jump.duel repPrices w w' := by
  rw [keptWeight]
  split_ifs with h
  · rw [Jump.duel_score _ _ _ h,Real.exp_sum]
    refine prod_congr rfl fun k hk ↦ congrArg Real.exp ?_
    have lt : k < w.length := mem_range.mp hk
    have lt' : w.length-1-k < w'.length := by omega
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,Jump.scoreAt,
      List.getElem?_eq_getElem lt,List.getElem?_eq_getElem lt']
    rfl
  · refine (sync_unequal _ _ _ ?_).symm
    rwa [List.length_reverse]

private theorem matchSum_rep (σ : ℝ) (u v : List Rep) :
    matchSum σ u v = Jump.markValue repPrices σ u v := by
  refine (offered_eq σ u fun w ↦ discard σ v fun w' ↦ keptWeight w w').symm.trans ?_
  exact congrArg (Jump.offered σ u) (funext fun w ↦
    (offered_eq σ v fun w' ↦ keptWeight w w').symm.trans
      (congrArg (Jump.offered σ v) (funext fun w' ↦ kept_duel w w')))

theorem matchSum_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (u v : List Rep) : 0 ≤ matchSum σ u v := by
  rw [matchSum_rep]
  exact Jump.markValue_nn repPrices hσ u v

private theorem window_score {k₀ J J' : ℕ} (hJ : J ≤ k₀) (hJ' : J' ≤ k₀) (k : ℕ) (w w' : List Rep) :
    windowSum k₀ k J J' w w' = Jump.windowScore repPrices (k₀-J) (k₀-J') k w w' := by
  refine sum_congr rfl fun i _ ↦ ?_
  rw [markAt,markAt,ite_eq_right (show ¬ k₀+i < J by omega),
    ite_eq_right (show ¬ k₀+(k-1-i) < J' by omega),show k₀+i-J = k₀-J+i by omega,
    show k₀+(k-1-i)-J' = k₀-J'+(k-1-i) by omega,Jump.scoreAt]
  cases w[k₀-J+i]? <;> cases w'[k₀-J'+(k-1-i)]? <;> rfl

/-- At most N₋ marks are discarded. So the term of the sum of Lemma 18 in which exactly the marks of the window remain
is at least e^{N₋ log σ + 𝒮}, where σ = tδ₀ ≤ 1. -/
theorem window_le {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1) {k₀ J J' : ℕ} (hJ : J ≤ k₀) (hJ' : J' ≤ k₀)
    (k : ℕ) (w w' : List Rep) :
    Real.exp (lossBound k₀ k w w' * Real.log σ + windowSum k₀ k J J' w w') ≤ matchSum σ w w' := by
  have h := Jump.trim repPrices w w' hσ.le small (k₀-J) (k₀-J') k
  rw [← window_score hJ hJ',← matchSum_rep] at h
  refine le_trans ?_ h
  rw [Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [← Real.exp_log (pow_pos hσ (Jump.loss (k₀-J) k w + Jump.loss (k₀-J') k w')),Real.log_pow,
    Nat.cast_add]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right ?_ (Real.log_nonpos hσ.le small))
  have left := Jump.loss_le w (k₀-J) k
  have right := Jump.loss_le w' (k₀-J') k
  have cut : ((k₀-J : ℕ):ℝ) ≤ k₀ := Nat.cast_le.mpr (Nat.sub_le _ _)
  have cut' : ((k₀-J' : ℕ):ℝ) ≤ k₀ := Nat.cast_le.mpr (Nat.sub_le _ _)
  rw [lossBound]
  linarith only [left,right,cut,cut']

/-! ### The conditional mean -/

/-- E[f | 𝔵,𝔶] for independent words of marks of the forward list of 𝔵 and the backward list of 𝔶, and independent
numbers of blanks on the two sides. The function f depends on the words and on the numbers of blanks. -/
def condMean (s : Forest → ℕ → ℝ) (x y : Bundle a b m)
    (f : List (List Mark) → List (List Mark) → ℕ → ℕ → ℝ) : ℝ :=
  ∑ Ξ ∈ listWords (forward x), ∑ Ξ' ∈ listWords (backward y),
    listProb s (forward x) Ξ * listProb s (backward y) Ξ' *
      ∑ i ∈ range (a+b), ∑ j ∈ range (a+b), blankLaw s a b i * blankLaw s a b j * f Ξ Ξ' i j

/-- The exponent -Φ(ξ) - Φ(ξ') + N₋ log σ + 𝒮, where σ = tδ₀ and k is the length of the window. -/
def pairExponent (s : Forest → ℕ → ℝ) (σ : ℝ) (k : ℕ) (x y : Bundle a b m)
    (Ξ Ξ' : List (List Mark)) (i j : ℕ) : ℝ :=
  -listΦ s (forward x) Ξ - listΦ s (backward y) Ξ' +
    lossBound (a+b) k (listMarks Ξ) (listMarks Ξ') * Real.log σ +
    windowSum (a+b) k i j (listMarks Ξ) (listMarks Ξ')

/-- **The lower bound for K(𝔵,𝔶)** in "The exponential mean": e^{ℓ(𝔵)+∑ℓ(𝔲̄ᵢ)} E[e^{-Φ(ξ)-Φ(ξ')+N₋ log(tδ₀)+𝒮} | 𝔵,𝔶]
is at most K(𝔵,𝔶), where σ = tδ₀ ≤ 1 and the 𝔲ᵢ are the units of 𝔶. This holds for every length k of the window. -/
theorem pair_bound (hs : Sites s) (ne : (a,b) ≠ (0,0)) {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1) (k : ℕ)
    (x y : Bundle a b m) :
    Real.exp (bundleCredit x + backCredit y) *
      condMean s x y (fun Ξ Ξ' i j ↦ Real.exp (pairExponent s σ k x y Ξ Ξ' i j)) ≤ bundleK σ x y := by
  rw [condMean,bundleK,dropSum,mul_sum]
  refine sum_le_sum fun Ξ hΞ ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun Ξ' hΞ' ↦ ?_
  have c := list_credit hs (forward x) hΞ
  have c' := list_credit hs (backward y) hΞ'
  rw [forward_credit] at c
  rw [backward_credit] at c'
  have p := listProb_nonneg hs (forward x) hΞ
  have p' := listProb_nonneg hs (backward y) hΞ'
  have r := listRef_nonneg (forward x) hΞ
  have M := matchSum_nonneg hσ.le (listMarks Ξ) (listMarks Ξ')
  have inner : ∑ i ∈ range (a+b), ∑ j ∈ range (a+b), blankLaw s a b i * blankLaw s a b j *
      Real.exp (pairExponent s σ k x y Ξ Ξ' i j) ≤
        Real.exp (-listΦ s (forward x) Ξ - listΦ s (backward y) Ξ') *
          matchSum σ (listMarks Ξ) (listMarks Ξ') := by
    refine (sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      (?_ : _ ≤ Real.exp (-listΦ s (forward x) Ξ - listΦ s (backward y) Ξ') *
        matchSum σ (listMarks Ξ) (listMarks Ξ'))
      (mul_nonneg (blankLaw_nonneg hs ne i) (blankLaw_nonneg hs ne j))).trans_eq ?_
    · rw [pairExponent,add_assoc,Real.exp_add]
      exact mul_le_mul_of_nonneg_left (window_le hσ small (mem_range.mp hi).le (mem_range.mp hj).le k _ _)
        (Real.exp_pos _).le
    · simp only [← sum_mul,← mul_sum,blankLaw_sum hs ne,mul_one,one_mul]
  have e : Real.exp (bundleCredit x + backCredit y) *
      Real.exp (-listΦ s (forward x) Ξ - listΦ s (backward y) Ξ') =
        Real.exp (bundleCredit x - listΦ s (forward x) Ξ) *
          Real.exp (backCredit y - listΦ s (backward y) Ξ') := by
    rw [← Real.exp_add,← Real.exp_add]
    exact congrArg Real.exp (by ring)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inner (mul_nonneg p p'))
    (Real.exp_pos _).le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul c c' (mul_nonneg p' (Real.exp_pos _).le) r) M)
  linear_combination (listProb s (forward x) Ξ * listProb s (backward y) Ξ' *
    matchSum σ (listMarks Ξ) (listMarks Ξ')) * e

/-- info: 'PaperLower.meanCount_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms meanCount_pos
/-- info: 'PaperLower.blankLaw_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blankLaw_sum
/-- info: 'PaperLower.windowSize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms windowSize_spec
/-- info: 'PaperLower.pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_bound

end
end PaperLower
