import Tests.Paper.Trails
import Growth1324.Lower.Finite.Prefixes.IntervalCosts

/-! # The weight of the joining cell, Section 4.2

The numbers of equations (26) and (27), the weights η and I, and the forest of a closed interval, all
as printed. After each definition a theorem gives its value in the library. The library places the
vertices of a forest one root at a time. The first section shows that this counts every allowed
interleaving once. -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Finset
noncomputable section

/-! ### The number of allowed interleavings -/

/-- Gaps for the vertices of S in postorder that satisfy the three conditions of an allowed
interleaving come from a placement root by root. -/
private theorem exists_choice (p : Code) (S : Forest) {l m : ℕ} (h : ℕ → ℕ)
    (bound : ∀ i < nodes S, l ≤ h i ∧ h i ≤ m)
    (mono : ∀ i j, i < j → j < nodes S → h i ≤ h j)
    (anc : ∀ i j, i < j → j < nodes S → rank S j < rank S i → h j - width p (h j) ≤ h i) :
    ∃ x : Choices p S l m, ∀ i < nodes S, gap x i = h i := by
  induction S generalizing l m h with
  | nil => exact ⟨(),fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | node c f hc hf =>
    have r : nodes c < nodes (.node c f) := by rw [nodes]; omega
    have hr := bound _ r
    obtain ⟨x,hx⟩ := hc (l := floorGap p l (h (nodes c))) (m := h (nodes c)) h
      (fun i hi ↦ ⟨max_le (bound i (hi.trans r)).1
        (anc i _ hi r (by rw [first_rank,child_rank hi]; omega)),mono i _ hi r⟩)
      (fun i j ij hj ↦ mono i j ij (hj.trans r))
      (fun i j ij hj e ↦ anc i j ij (hj.trans r)
        (by rw [child_rank hj,child_rank (ij.trans hj)]; omega))
    have shift (i : ℕ) (hi : i < nodes f) : nodes c+1+i < nodes (.node c f) := by
      rw [nodes]; omega
    obtain ⟨y,hy⟩ := hf (l := h (nodes c)) (m := m) (fun i ↦ h (nodes c+1+i))
      (fun i hi ↦ ⟨mono (nodes c) (nodes c+1+i) (by omega) (shift i hi),(bound _ (shift i hi)).2⟩)
      (fun i j ij hj ↦ mono (nodes c+1+i) (nodes c+1+j) (by omega) (shift j hj))
      (fun i j ij hj e ↦ anc (nodes c+1+i) (nodes c+1+j) (by omega) (shift j hj)
        (by rw [next_rank,next_rank]; omega))
    let v : Σ j : ↥(Ico l (m+1)), Choices p c (floorGap p l j.val) j.val × Choices p f j.val m :=
      ⟨⟨h (nodes c),mem_Ico.mpr ⟨hr.1,Nat.lt_succ_of_le hr.2⟩⟩,x,y⟩
    refine ⟨v,fun i hi ↦ ?_⟩
    rw [nodes] at hi
    have step : readGap p (.node c f) l m v i =
        if i < nodes c then readGap p c (floorGap p l (h (nodes c))) (h (nodes c)) x i
        else if i = nodes c then h (nodes c)
        else readGap p f (h (nodes c)) m y (i-(nodes c+1)) := rfl
    refine step.trans ?_
    split_ifs with a b
    · exact hx i a
    · exact (congrArg h b).symm
    · exact (hy (i-(nodes c+1)) (by omega)).trans (congrArg h (by omega))

private theorem barrier_width (F : Forest) {j : ℕ} (hj : j ≤ nodes F) :
    j - width (Context.code F) j = Context.barrier F j := by
  rw [Context.code,width_profile _ hj]
  exact Nat.sub_sub_self (Profile.bounded _ j)

private theorem legal {F S : Forest} {l : ℕ} (x : Choices (Context.code F) S l (nodes F)) :
    Eight.Legal F S (gap x) where
  bound i hi := (gap_bounds x hi).2
  mono i j ij hj := by
    rcases ij.eq_or_lt with rfl|h
    · exact le_rfl
    · exact (ordered x h hj).1
  valid i j ij hj e := by
    have h := (ordered x ij hj).2 e
    rwa [barrier_width F (gap_bounds x hj).2] at h

/-- The interleavings of F with S whose vertices of S all lie at gap l or later. -/
private theorem card_from (F S : Forest) (l : ℕ) :
    Nat.card {x : Context.Layout F S // ∀ i < nodes S, l ≤ Eight.gap x i} =
      place (Context.code F) S l (nodes F) := by
  rw [← card_choices]
  let v (x : Choices (Context.code F) S l (nodes F)) :
      {x : Context.Layout F S // ∀ i < nodes S, l ≤ Eight.gap x i} :=
    ⟨Eight.layout (gap x) (legal x),fun i hi ↦
      (gap_bounds x hi).1.trans_eq (Eight.gap_layout (legal x) hi).symm⟩
  refine (Nat.card_congr (Equiv.ofBijective v ⟨fun x y e ↦ ?_,fun w ↦ ?_⟩)).symm
  · refine recover x y fun i hi ↦ ?_
    have h : Eight.gap (v x).val i = Eight.gap (v y).val i := by rw [e]
    exact (Eight.gap_layout (legal x) hi).symm.trans (h.trans (Eight.gap_layout (legal y) hi))
  · obtain ⟨x,hx⟩ := exists_choice (Context.code F) S (Eight.gap w.val)
      (fun i hi ↦ ⟨w.property i hi,Eight.gap_le w.val hi⟩)
      (fun i j ij hj ↦ Eight.gap_mono w.val ij.le hj)
      (fun i j ij hj e ↦ (barrier_width F (Eight.gap_le w.val hj)).trans_le
        (Eight.gap_valid w.val ij hj e))
    exact ⟨x,Subtype.ext (Eight.layout_ext fun i hi ↦
      (Eight.gap_layout (legal x) hi).trans (hx i hi))⟩

private theorem card_all (F S : Forest) :
    Nat.card (Context.Layout F S) = allAt (Context.code F) S := by
  rw [allAt,Context.code_length,← card_from]
  exact Nat.card_congr
    ⟨fun x ↦ ⟨x,fun _ _ ↦ Nat.zero_le _⟩,Subtype.val,fun _ ↦ rfl,fun _ ↦ rfl⟩

/-- **The library counts each allowed interleaving of F with S once.** -/
theorem B₂_placements (F S : Forest) : B₂ F S = allAt (Context.code F) S := by
  rw [B₂,← Eight.allCount_eq,Eight.allCount,card_all]

/-- B°(D,H), after equation (27). For D ≠ ∅ it is the number of allowed interleavings of D with H in
which some vertex of H is placed at gap 0, and B°(∅,H) = 1. Here `Eight.gap x i` is the gap of the
i-th vertex of H in postorder. -/
def B₀ (D H : Forest) : ℕ :=
  if D = .nil then 1
  else Nat.card {x : Context.Layout D H // ∃ i < nodes H, Eight.gap x i = 0}

private theorem code_nil : Context.code .nil = [] :=
  List.length_eq_zero_iff.mp (Context.code_length .nil)

theorem B₀_placements (D H : Forest) : B₀ D H = hit (Context.code D) H := by
  unfold B₀
  split_ifs with h
  · rw [h,code_nil,Jump.tie]
  have n : 0 < nodes D := by
    cases D with
    | nil => exact absurd rfl h
    | node c f => rw [nodes]; omega
  have pos : 1 ≤ (Context.code D).length := n.trans_eq (Context.code_length D).symm
  have em : ¬ (Context.code D).isEmpty = true := by
    rw [List.isEmpty_iff]
    intro e
    rw [e] at pos
    exact Nat.not_succ_le_zero 0 pos
  have o : omitted (Context.code D) H =
      Nat.card {x : Context.Layout D H // ¬ ∃ i < nodes H, Eight.gap x i = 0} := by
    rw [omitted,ite_eq_right em,tail,all_part _ _ pos le_rfl,Context.code_length,← card_from]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ⟨?_,fun a i hi ↦ ?_⟩)
    · rintro a ⟨i,hi,e⟩
      have := a i hi
      omega
    · exact Nat.one_le_iff_ne_zero.mpr fun e ↦ a ⟨i,hi,e⟩
  have s : Nat.card {x : Context.Layout D H // ∃ i < nodes H, Eight.gap x i = 0} +
      Nat.card {x : Context.Layout D H // ¬ ∃ i < nodes H, Eight.gap x i = 0} =
      Nat.card (Context.Layout D H) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _)
  rw [hit,← card_all,o,← s,Nat.add_sub_cancel]

/-! ### The weights of the page -/

/-- J(F,F'), equation (26), the total weight of the joining cell. -/
def J₂ (F F' : Forest) : ℝ := ∑' S : Forest, z^nodes S * B₂ F S * B₂ F' S.mirror

/-- 𝒢(D,D'), equation (27). The forest H is the child forest of a root of S. -/
def 𝒢 (D D' : Forest) : ℝ := ∑' H : Forest, z^nodes H * B₀ D H * B₀ D' H.mirror

/-- η(D) = 𝒢(D,∅)/g₀, the weight of an unmarked jump, before equation (28). -/
def η (D : Forest) : ℝ := 𝒢 D .nil / g₀

/-- I(D,D') = 𝒢(D,D')/g₀ + η(D)η(D'), the weight of two matched jumps, before equation (28). -/
def I₂ (D D' : Forest) : ℝ := 𝒢 D D' / g₀ + η D * η D'

/-- The series (26) converges, and `J₂` is its sum in the library. -/
theorem J₂_sum (F F' : Forest) :
    HasSum (fun S : Forest ↦ z^nodes S * B₂ F S * B₂ F' S.mirror)
      (joint z (Context.code F) (Context.code F')) := by
  have h := Jump.all_sum Bind.root_ok (Context.code_whole F) (Context.code_whole F').1
  rw [rate_z] at h
  refine Eq.mp (congrArg (HasSum · _) (funext fun S ↦ ?_)) h
  rw [B₂_placements,B₂_placements]
  rfl

theorem J₂_eq (F F' : Forest) : J₂ F F' = joint z (Context.code F) (Context.code F') :=
  (J₂_sum F F').tsum_eq

/-- The series (27) converges, and `𝒢` is its sum in the library. -/
theorem 𝒢_sum (D D' : Forest) :
    HasSum (fun H : Forest ↦ z^nodes H * B₀ D H * B₀ D' H.mirror)
      (retained z (Context.code D) (Context.code D')) := by
  have h := Jump.piece_sum Bind.root_ok (Context.code_whole D) (Context.code_whole D')
  rw [rate_z] at h
  refine Eq.mp (congrArg (HasSum · _) (funext fun H ↦ ?_)) h
  rw [B₀_placements,B₀_placements]
  rfl

theorem 𝒢_eq (D D' : Forest) : 𝒢 D D' = retained z (Context.code D) (Context.code D') :=
  (𝒢_sum D D').tsum_eq

/-- η(D) in terms of the library. -/
theorem η_eq (D : Forest) : η D = retained z (Context.code D) [] / g₀ := by
  rw [η,𝒢_eq,code_nil]

/-- I(D,D') is the interaction of the library. -/
theorem I₂_eq (D D' : Forest) : I₂ D D' = interaction z g₀ (Context.code D) (Context.code D') := by
  rw [I₂,𝒢_eq,η_eq,η_eq]
  rfl

/-! ### The forest of a closed interval -/

/-- D(i,j), "Closed intervals" in Section 4.2. For a closed interval [i,j] it arises from E_j by
|E_j|-(j-i) promotions. -/
def between (F : Forest) (K : GapInterval) : Forest :=
  promote^[nodes (gapForest F K.hi) - (K.hi - K.lo)] (gapForest F K.hi)

/-- **The forest of a closed interval of the page is the label of this interval in the library.** -/
theorem interval_label (F : Forest) {K : GapInterval} (h : Closed F K) :
    Context.code (between F K) = Jump.label (Context.code F) ⟨K.hi,K.lo⟩ := by
  have lt : K.hi < (Context.gaps F ++ [F]).length := by
    rw [List.length_append,Context.gap_length]
    exact Nat.lt_succ_of_le h.2.1
  have e : (Context.gaps F ++ [F])[K.hi]? = some (gapForest F K.hi) := by
    rw [gapForest,List.getD_eq_getElem _ _ lt]
    exact List.getElem?_eq_getElem lt
  exact (Motif.Ledger.window e (.refl _) h.1 h.2.2).symm

/-- info: 'PaperLower.B₂_placements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms B₂_placements
/-- info: 'PaperLower.B₀_placements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms B₀_placements
/-- info: 'PaperLower.J₂_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms J₂_sum
/-- info: 'PaperLower.𝒢_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms 𝒢_sum
/-- info: 'PaperLower.η_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms η_eq
/-- info: 'PaperLower.I₂_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms I₂_eq
/-- info: 'PaperLower.interval_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms interval_label

end
end PaperLower
