module

public import Growth1324.Lower.MarkedPairs.PathProducts
public import Growth1324.Lower.JoiningCell.EndpointScores

/-! # Profile domination for the infinite forest sums

Increasing a coordinate relaxes the lower cut for the children.
For a retained placement of a nonempty forest the first root either sits at gap zero or
has a child placement that uses zero. This makes the mixed difference
monotone even though it was defined by subtraction.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts
open Forest Finset
noncomputable section

structure Wider (p q : Code) : Prop where
  len : p.length = q.length
  le : ∀ j ≤ p.length, width p j ≤ width q j

namespace Wider
variable {p q u v : Code} {g : ℕ} {r : ℝ}

theorem refl (p : Code) : Wider p p := ⟨rfl,fun _ _ ↦ le_rfl⟩

theorem take (h : Wider p q) {i : ℕ} (hi : i ≤ p.length) : Wider (p.take i) (q.take i) := by
  refine ⟨by simp [h.len],?_⟩
  intro j hj
  rw [List.length_take,min_eq_left hi] at hj
  cases j with
  | zero => exact le_rfl
  | succ j =>
    have e := h.le _ (hj.trans hi)
    simpa [width,List.getElem?_take_of_lt (show j < i from hj)] using e

theorem slice (h : Wider p q) (i j : ℕ) : Wider (part p i j) (part q i j) := by
  refine ⟨by simp [length_part,h.len],?_⟩
  intro k hk
  rw [length_part] at hk
  rw [width_part _ _ _ _ (by omega),width_part _ _ _ _ (by omega)]
  by_cases e : k = 0
  · simp [e]
  exact min_le_min_right _ (h.le _ (by omega))

theorem place_le (h : Wider p q) (f : Forest) {i j m : ℕ} (hi : j ≤ i) (hm : m ≤ p.length) :
    place p f i m ≤ place q f j m := by
  induction f generalizing i j m with
  | nil => exact le_rfl
  | node c f hc hf =>
    rw [place,place]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (Ico_subset_Ico hi le_rfl))
    intro k hk
    have e := (Nat.le_of_lt_succ (mem_Ico.mp hk).2).trans hm
    exact Nat.mul_le_mul (hc (max_le_max hi (Nat.sub_le_sub_left (h.le _ e) k)) e)
      (hf le_rfl hm)

theorem first_le (h : Wider p q) (f : Forest) {m : ℕ} (hm : m ≤ p.length) :
    place p f 0 m - place p f 1 m ≤ place q f 0 m - place q f 1 m := by
  induction f generalizing m with
  | nil => exact le_rfl
  | node c f hc _ =>
    have split (a : Code) :
        place a (.node c f) 0 m - place a (.node c f) 1 m =
        place a f 0 m + ∑ j ∈ Ico 1 (m+1),
          (place a c (floorGap a 0 j) j - place a c (floorGap a 1 j) j) * place a f j m := by
      rw [place,place,sum_eq_sum_Ico_succ_bot (by omega)]
      simp only [floorGap,Nat.zero_sub,max_self,(end_zero a c).2,one_mul,Nat.sub_mul]
      rw [Finset.sum_tsub_distrib _ (fun j _ ↦ Nat.mul_le_mul_right _
        (restrict_left a c (max_le_max_right _ (Nat.zero_le 1))))]
      have he := Finset.sum_le_sum (s := Ico 1 (m+1)) fun j _ ↦ Nat.mul_le_mul_right
        (place a f j m) (restrict_left a c (k := j)
          (max_le_max_right (j-width a j) (Nat.zero_le 1)))
      exact (Nat.add_sub_assoc he _)
    rw [split,split]
    refine Nat.add_le_add (h.place_le _ le_rfl hm) (sum_le_sum fun j hj ↦
      Nat.mul_le_mul ?_ (h.place_le _ le_rfl hm))
    have ej := (Nat.le_of_lt_succ (mem_Ico.mp hj).2).trans hm
    by_cases e : j ≤ width p j
    · simp only [floorGap,Nat.sub_eq_zero_of_le e,Nat.sub_eq_zero_of_le (e.trans (h.le _ ej)),
        max_eq_left (Nat.zero_le _)]
      exact hc ej
    have eq : floorGap p 0 j = floorGap p 1 j := by unfold floorGap; omega
    simp [eq]

theorem hit_le (h : Wider p q) (f : Forest) : hit p f ≤ hit q f := by
  by_cases e : p = []
  · subst p
    have eq : q = [] := List.length_eq_zero_iff.mp h.len.symm
    subst q
    exact le_rfl
  have hp := List.length_pos_iff.mpr e
  have hq := hp.trans_eq h.len
  have ne := List.length_pos_iff.mp hq
  simp only [hit,omitted,List.isEmpty_iff,ite_eq_right e,ite_eq_right ne,tail]
  rw [all_part _ _ hp le_rfl,all_part _ _ hq le_rfl,allAt,allAt,← h.len]
  exact h.first_le f le_rfl

theorem retained_le (hr : SmallRoot g r) (h : Wider p q) (k : Wider u v)
    (hp : Whole p) (hq : Whole q) (hu : Whole u) (hv : Whole v) :
    retained (rate g) p u ≤ retained (rate g) q v := by
  unfold retained
  have hn : 0 ≤ rate g := by unfold rate; positivity
  exact (retained_sum hr hp hu).summable.tsum_le_tsum (fun f ↦
    mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.hit_le _)) (pow_nonneg hn _))
      (Nat.cast_le.mpr (k.hit_le _)) (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg hn _) (Nat.cast_nonneg _))) (retained_sum hr hq hv).summable

theorem single (hr : SmallRoot g r) (h : Wider p q) {j : ℕ} (hj : j ≤ p.length) :
    joint (rate g) (part p (j-width p j) j) [] ≤ joint (rate g) (part q (j-width q j) j) [] := by
  have hn : 0 ≤ rate g := by unfold rate; positivity
  unfold joint
  refine (joint_sum hr (normal_part _ _ _) whole_nil).summable.tsum_le_tsum
    (fun f ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ?_) (pow_nonneg hn _)) (Nat.cast_nonneg _))
    (joint_sum hr (normal_part _ _ _) whole_nil).summable
  rw [all_part _ _ (Nat.sub_le ..) hj,all_part _ _ (Nat.sub_le ..) (hj.trans_eq h.len)]
  exact h.place_le _ (Nat.sub_le_sub_left (h.le _ hj) j) hj

end Wider
end
end Domino.Checker.Direct.Cuts
namespace Domino.Checker.Direct.Cuts.Wider
open Forest
noncomputable section

variable {p q u v : Code} {g : ℕ} {r : ℝ}

theorem den_nn (hr : SmallRoot g r) : 0 ≤ den g r :=
  div_nonneg (den_pos hr).le unit_pos.le

theorem retain_nn (g : ℕ) (p q : Code) : 0 ≤ retained (rate g) p q := by
  unfold retained rate
  exact tsum_nonneg fun _ ↦ by positivity

theorem interaction_le (hr : SmallRoot g r) (h : Wider p q) (k : Wider u v)
    (hp : Whole p) (hq : Whole q) (hu : Whole u) (hv : Whole v) :
    interaction (rate g) (den g r) p u ≤ interaction (rate g) (den g r) q v := by
  unfold interaction
  have hd := den_nn hr
  exact add_le_add (div_le_div_of_nonneg_right (retained_le hr h k hp hq hu hv) hd)
    (mul_le_mul
      (div_le_div_of_nonneg_right (retained_le hr h (refl []) hp hq whole_nil whole_nil) hd)
      (div_le_div_of_nonneg_right (retained_le hr k (refl []) hu hv whole_nil whole_nil) hd)
      (div_nonneg (retain_nn _ _ _) hd) (div_nonneg (retain_nn _ _ _) hd))

theorem interaction_nn (hr : SmallRoot g r) (p q : Code) :
    0 ≤ interaction (rate g) (den g r) p q :=
  add_nonneg (div_nonneg (retain_nn _ _ _) (den_nn hr))
    (mul_nonneg (div_nonneg (retain_nn _ _ _) (den_nn hr))
      (div_nonneg (retain_nn _ _ _) (den_nn hr)))

private theorem list_le (l : List ℕ) {F G : ℕ → ℝ} (h : ∀ i ∈ l, F i ≤ G i) :
    (l.map F).sum ≤ (l.map G).sum := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h _ (by simp)) (ih fun j hj ↦ h j (by simp [hj]))

private theorem list_nn (l : List ℕ) {F : ℕ → ℝ} (h : ∀ i ∈ l, 0 ≤ F i) :
    0 ≤ (l.map F).sum := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (h _ (by simp)) (ih fun j hj ↦ h j (by simp [hj]))

theorem edge_nn (g : ℕ) (p : Code) : 0 ≤ joint (rate g) p [] := by
  unfold joint rate
  exact tsum_nonneg fun _ ↦ by positivity

theorem paths_nn (hr : SmallRoot g r) (k : ℕ) (p : Code) :
    0 ≤ paths (rate g) (den g r) k p := by
  induction k generalizing p with
  | zero => exact zero_le_one
  | succ k ih =>
    rw [paths]
    exact add_nonneg zero_le_one (list_nn _ fun _ _ ↦ mul_nonneg
      (div_nonneg (edge_nn _ _) (den_nn hr)) (ih _))

theorem paths_le (hr : SmallRoot g r) (k : ℕ) (h : Wider p q) :
    paths (rate g) (den g r) k p ≤ paths (rate g) (den g r) k q := by
  induction k generalizing p q with
  | zero => exact le_rfl
  | succ k ih =>
    rw [paths,paths,← h.len]
    refine add_le_add le_rfl (list_le _ fun i hi ↦ mul_le_mul
      (div_le_div_of_nonneg_right (single hr h (List.mem_range.mp hi)) (den_nn hr))
      (ih (h.slice _ _)) (paths_nn hr _ _) (div_nonneg (edge_nn _ _) (den_nn hr)))

theorem act_nn (hr : SmallRoot g r) (p : Code) {F : Code → ℝ} (hf : ∀ x, 0 ≤ F x) :
    0 ≤ act (rate g) (den g r) p F :=
  list_nn _ fun _ _ ↦ mul_nonneg (paths_nn hr _ _) (hf _)

theorem act_le (hr : SmallRoot g r) (hp : Whole p) (hq : Whole q) (h : Wider p q)
    {F G : Code → ℝ} (hf : ∀ x, 0 ≤ F x) (hg : ∀ x, 0 ≤ G x)
    (fg : ∀ x y, Whole x → Whole y → Wider x y → F x ≤ G y) :
    act (rate g) (den g r) p F ≤ act (rate g) (den g r) q G := by
  have len := h.len
  have cut {i : ℕ} (hi : i ≤ p.length) (e : width p i = i) : width q i = i := by
    have hh := width_part q 0 q.length i (by omega)
    rw [show part q 0 q.length = q by simpa [part,Normal] using hq.1,zero_add] at hh
    have he := h.le i hi
    omega
  have filterSum (l : List ℕ) (P : ℕ → Bool) (A : ℕ → ℝ) :
      ((l.filter P).map A).sum = (l.map fun i ↦ if P i then A i else 0).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => cases e : P i <;> simp [e,ih]
  unfold act
  rw [filterSum,filterSum,← h.len]
  refine list_le _ fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  by_cases e : width p i = i
  · have d := cut (Nat.le_of_lt_succ hi') e
    simp only [e,d,beq_self_eq_true,ite_true]
    exact mul_le_mul (paths_le hr _ (h.slice _ _))
      (fg _ _ (prefix_whole hp i hi' e) (prefix_whole hq i (by omega) d)
        (h.take (by omega))) (hf _) (paths_nn hr _ _)
  simp only [beq_iff_eq,ite_eq_right e]
  split
  · exact mul_nonneg (paths_nn hr _ _) (hg _)
  exact le_rfl
/-- At a small root, widening both whole codes at fixed lengths to whole codes can only increase `paired`. -/
theorem paired_le (hr : SmallRoot g r) (h : Wider p q) (k : Wider u v)
    (hp : Whole p) (hq : Whole q) (hu : Whole u) (hv : Whole v) :
    paired (rate g) (den g r) p u ≤ paired (rate g) (den g r) q v := by
  unfold paired
  refine act_le hr hu hv k (fun _ ↦ act_nn hr _ (fun _ ↦ interaction_nn hr _ _))
    (fun _ ↦ act_nn hr _ (fun _ ↦ interaction_nn hr _ _)) ?_
  intro a b ha hb hab
  exact act_le hr hp hq h (fun _ ↦ interaction_nn hr _ _) (fun _ ↦ interaction_nn hr _ _)
    fun _ _ hx hy hxy ↦ interaction_le hr hxy hab hx hy ha hb

end
end Domino.Checker.Direct.Cuts.Wider
