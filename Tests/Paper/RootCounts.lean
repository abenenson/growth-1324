import Tests.Paper.SecondHalfDefinitions

/-! # Section 5.4, the functions N⁼ and N^≥

They count roots w of T* by the forest E_w of the earlier siblings of w. -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
noncomputable section

/-- The number 1 if the statement P holds and 0 otherwise. -/
def ind (P : Prop) : ℝ := open Classical in if P then 1 else 0

/-- The number of roots w of F for which E_w satisfies P and at least i steps from a vertex to its
first child are possible, beginning with w. The forest E stands before the roots of F. -/
def rootCount (P : Forest → Prop) (i : ℕ) : Forest → Forest → ℝ
  | _, .nil => 0
  | E, .node H G => ind (P E ∧ i ≤ firstDepth H) + rootCount P i (E.join (.node H .nil)) G

/-- N⁼_{G,i}(T), the number of roots w of T* with E_w = G and at least i first-child steps. -/
def Neq (G : Forest) (i : ℕ) (T : Forest) : ℝ := rootCount (· = G) i .nil T.mirror

/-- N^≥_{G,i}(T), the same number with the condition that E_w becomes G after some number of
promotions, possibly none. -/
def Nge (G : Forest) (i : ℕ) (T : Forest) : ℝ := rootCount (Promotes · G) i .nil T.mirror

theorem ind_range (P : Prop) : 0 ≤ ind P ∧ ind P ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

theorem ind_true {P : Prop} (h : P) : ind P = 1 := by
  unfold ind
  exact ite_eq_left h

theorem ind_false {P : Prop} (h : ¬P) : ind P = 0 := by
  unfold ind
  exact ite_eq_right h

theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]

theorem rootCount_join (P : Forest → Prop) (i : ℕ) (E F G : Forest) :
    rootCount P i E (F.join G) = rootCount P i E F + rootCount P i (E.join F) G := by
  induction F generalizing E with
  | nil => simp [Forest.join,rootCount]
  | node H F _ ih => simp [Forest.join,rootCount,ih,Forest.join_assoc,add_assoc]

/-- Each root is counted at most once. -/
theorem rootCount_range (P : Forest → Prop) (i : ℕ) (E F : Forest) :
    0 ≤ rootCount P i E F ∧ rootCount P i E F ≤ (rootForests F).length := by
  induction F generalizing E with
  | nil => simp [rootCount,rootForests]
  | node H G _ ih =>
    have a := ind_range (P E ∧ i ≤ firstDepth H)
    have b := ih (E.join (.node H .nil))
    rw [rootCount,rootForests,List.length_cons,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith [a.1,a.2,b.1,b.2]

theorem rootForests_mirror (T : Forest) :
    (rootForests T.mirror).length = (rootForests T).length := by
  have join (F G : Forest) :
      (rootForests (F.join G)).length = (rootForests F).length + (rootForests G).length := by
    induction F with
    | nil => simp [Forest.join,rootForests]
    | node H F _ ih =>
      simp only [Forest.join,rootForests,List.length_cons,ih]
      omega
  induction T with
  | nil => rfl
  | node H G _ ih =>
    rw [Forest.mirror,join,ih]
    rfl

private theorem promotes_nil {F G : Forest} (h : Promotes F G) (e : F = .nil) : G = .nil := by
  induction h with
  | refl => exact e
  | step _ ih =>
    rw [ih]
    rfl

/-- The function `censored` of the library is the indicator of the promotion to G ≠ ∅. -/
theorem censored_eq {G : Forest} (hG : G ≠ .nil) (F : Forest) :
    Rates.censored G F = ind (Promotes F G) := by
  by_cases e : F = .nil
  · rw [ind_false fun h ↦ hG (promotes_nil h e),Rates.censored,dite_eq_left e]
  rw [Rates.censored,dite_eq_right e]
  by_cases h : G = F
  · subst h
    rw [ite_eq_left rfl,(Eight.censor_range G (promote G)).2 (promote_lt e),add_zero,
      ind_true (.refl G)]
  rw [ite_eq_right h,zero_add,censored_eq hG (promote F)]
  exact ind_congr ⟨fun p ↦ (Promotes.step (.refl F)).trans p,
    fun p ↦ p.split.resolve_left (Ne.symm h)⟩
termination_by nodes F
decreasing_by exact promote_lt e

private theorem count_node (P : Forest → Prop) (i : ℕ) (H G : Forest) :
    rootCount P i .nil (Forest.node H G).mirror =
      ind (P G.mirror ∧ i ≤ firstDepth H.mirror) + rootCount P i .nil G.mirror := by
  rw [Forest.mirror,rootCount_join,rootCount,rootCount,add_zero]
  exact add_comm _ _

/-- N⁼_{G,i} is the exact event of the library. -/
theorem Neq_eq (G : Forest) (i : ℕ) (T : Forest) : Neq G i T = Eight.vEvent false G i T := by
  unfold Neq
  induction T with
  | nil => rfl
  | node H K _ ih =>
    rw [count_node,ih,Eight.vEvent]
    congr 1
    change _ = if i ≤ firstDepth H.mirror then (if G = K.mirror then 1 else 0) else 0
    by_cases h : i ≤ firstDepth H.mirror
    · rw [ite_eq_left h]
      by_cases e : G = K.mirror
      · rw [ite_eq_left e]
        exact ind_true ⟨e.symm,h⟩
      · rw [ite_eq_right e]
        exact ind_false fun p ↦ e p.1.symm
    · rw [ite_eq_right h]
      exact ind_false fun p ↦ h p.2

/-- N^≥_{G,i} for a nonempty label G is the promoted event of the library. -/
theorem Nge_eq {G : Forest} (hG : G ≠ .nil) (i : ℕ) (T : Forest) :
    Nge G i T = Eight.vEvent true G i T := by
  unfold Nge
  induction T with
  | nil => rfl
  | node H K _ ih =>
    rw [count_node,ih,Eight.vEvent]
    congr 1
    change _ = if i ≤ firstDepth H.mirror then Rates.censored G K.mirror else 0
    rw [censored_eq hG]
    by_cases h : i ≤ firstDepth H.mirror
    · rw [ite_eq_left h]
      exact ind_congr ⟨fun p ↦ p.1,fun p ↦ ⟨p,h⟩⟩
    · rw [ite_eq_right h]
      exact ind_false fun p ↦ h p.2

/-- info: 'PaperLower.Neq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Neq_eq
/-- info: 'PaperLower.Nge_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Nge_eq

end
end PaperLower
