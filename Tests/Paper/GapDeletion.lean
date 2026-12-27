import Tests.Paper.Blocks
import Growth1324.Lower.Finite.Copies.Gaps.DeletionPath

/-! # The deletion of inner gaps, Section 4.3

To delete an inner gap of a forest means to keep the other gaps and to call an interval between two
of them closed if it was closed before. This file proves that the result is again a forest, with
one vertex less, and that the library deletes the same gaps with the same factors. -/
namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind
open Domino.Checker.Direct Domino.Checker.Direct.Cuts
noncomputable section

/-! ### The definitions of the page -/

/-- F' arises from F by deletion of the inner gap k. The gap i of F' is the gap `Copy.skip k i` of
F, which is i before the gap k and i+1 from there on. -/
def DeletesGap (k : ℕ) (F F' : Forest) : Prop :=
  0 < k ∧ k < nodes F ∧ nodes F' + 1 = nodes F ∧ ∀ i j, i ≤ j → j ≤ nodes F' →
    (Closed F' ⟨i,j⟩ ↔ Closed F ⟨Copy.skip k i,Copy.skip k j⟩)

open Classical in
/-- The factor χ_k of the deleted gap k: 1/(2-χ) if [k,k+1] is closed at that moment, and χ
otherwise. -/
def gapFactor (F : Forest) (k : ℕ) : ℝ := if Closed F ⟨k,k+1⟩ then 1/(2-χ) else χ

/-- D arises from F by deletion of the listed inner gaps one after the other, and f is the product
of their factors. Each number in the list refers to the forest at that moment. -/
def Deletions : Forest → List ℕ → Forest → ℝ → Prop
  | F, [], D, f => D = F ∧ f = 1
  | F, k :: ks, D, f => ∃ F₁ f₁, DeletesGap k F F₁ ∧ Deletions F₁ ks D f₁ ∧
      f = gapFactor F k * f₁

/-! ### The forests of the gaps after a new last root -/

private theorem gap_last (F : Forest) : gapForest F (nodes F) = F := by
  have len : (Context.gaps F).length = nodes F := Context.gap_length F
  rw [gapForest,List.getD_append_right _ _ _ _ len.le,len,Nat.sub_self]
  rfl

private theorem gap_before (F : Forest) {j : ℕ} (h : j < nodes F) :
    gapForest F j = (Context.gaps F).getD j .nil :=
  List.getD_append _ _ _ _ (h.trans_eq (Context.gap_length F).symm)

private theorem root_gaps (P C : Forest) : Context.gaps (P.join (.node C .nil)) ++
    [P.join (.node C .nil)] =
      Context.gaps P ++ (P :: (Context.gaps C ++ [P.join (.node C .nil)])) := by
  rw [Context.gaps_root,List.append_assoc]
  rfl

private theorem root_before (P C : Forest) {j : ℕ} (h : j < nodes P) :
    gapForest (P.join (.node C .nil)) j = gapForest P j := by
  rw [gapForest,root_gaps,List.getD_append _ _ _ _ (h.trans_eq (Context.gap_length P).symm),
    gap_before P h]

private theorem root_at (P C : Forest) :
    gapForest (P.join (.node C .nil)) (nodes P) = P := by
  have len : (Context.gaps P).length = nodes P := Context.gap_length P
  rw [gapForest,root_gaps,List.getD_append_right _ _ _ _ len.le,len,Nat.sub_self]
  rfl

private theorem root_below (P C : Forest) {i : ℕ} (h : i < nodes C) :
    gapForest (P.join (.node C .nil)) (nodes P+(i+1)) = gapForest C i := by
  have len : (Context.gaps P).length = nodes P := Context.gap_length P
  rw [gapForest,root_gaps,List.getD_append_right _ _ _ _ (len.trans_le (Nat.le_add_right _ _)),
    len,Nat.add_sub_cancel_left,List.getD_cons_succ,
    List.getD_append _ _ _ _ (h.trans_eq (Context.gap_length C).symm),gap_before C h]

private theorem root_nodes (P C : Forest) :
    nodes (P.join (.node C .nil)) = nodes P + (nodes C + 1) := by
  rw [nodes_join]
  simp [nodes]

/-! ### Which numbers |E_j| belong to a forest -/

/-- Numbers w(0),…,w(n) are the numbers |E_j| of a forest if w(j) ≤ j, w(n) = n, and an interval
[j,m] closed for w can be continued to the left by any interval closed for w. -/
private theorem forest_of_widths (n : ℕ) (w : ℕ → ℕ) (le : ∀ j ≤ n, w j ≤ j) (full : w n = n)
    (nest : ∀ j m, j ≤ m → m ≤ n → m - w m ≤ j → m - w m ≤ j - w j) :
    ∃ F : Forest, nodes F = n ∧ ∀ j ≤ n, nodes (gapForest F j) = w j := by
  classical
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|pos
    · refine ⟨.nil,rfl,fun j hj ↦ ?_⟩
      obtain rfl := Nat.eq_zero_of_le_zero hj
      rw [full]
      rfl
    let k := Nat.findGreatest (fun k ↦ w k = k) (n-1)
    have hk : k ≤ n-1 := Nat.findGreatest_le _
    have top : w k = k := Nat.findGreatest_spec (P := fun k ↦ w k = k) (Nat.zero_le (n-1))
      (Nat.eq_zero_of_le_zero (le 0 (Nat.zero_le n)))
    have later : ∀ m, k < m → m ≤ n-1 → w m ≠ m := fun m h h' ↦
      Nat.findGreatest_is_greatest (P := fun k ↦ w k = k) h h'
    have small : ∀ i < n-k-1, w (k+(i+1)) ≤ i := by
      intro i hi
      have a := later (k+(i+1)) (by omega) (by omega)
      have b := le (k+(i+1)) (by omega)
      have c := nest k (k+(i+1)) (by omega) (by omega)
      omega
    obtain ⟨P,sizeP,widthP⟩ := ih k (by omega) w (fun j hj ↦ le j (by omega)) top
      (fun j m jm hm ↦ nest j m jm (by omega))
    let v (i : ℕ) : ℕ := if i = n-k-1 then n-k-1 else w (k+(i+1))
    have at_end : v (n-k-1) = n-k-1 := ite_eq_left rfl
    have inside : ∀ i < n-k-1, v i = w (k+(i+1)) := fun i hi ↦ ite_eq_right hi.ne
    obtain ⟨C,sizeC,widthC⟩ := ih (n-k-1) (by omega) v
      (fun i hi ↦ by
        rcases hi.eq_or_lt with rfl|lt
        · exact at_end.le
        · rw [inside i lt]
          exact small i lt)
      at_end
      (fun i m im hm h ↦ by
        rcases hm.eq_or_lt with rfl|lt
        · rw [at_end,Nat.sub_self]
          exact Nat.zero_le _
        · have a := small i (by omega)
          have b := small m lt
          have c := nest (k+(i+1)) (k+(m+1)) (by omega) (by omega)
          rw [inside m lt] at h ⊢
          rw [inside i (by omega)]
          omega)
    have size : nodes (P.join (.node C .nil)) = n := by
      rw [root_nodes,sizeP,sizeC]
      omega
    refine ⟨P.join (.node C .nil),size,fun j hj ↦ ?_⟩
    rcases hj.eq_or_lt with rfl|lt
    · have e := gap_last (P.join (.node C .nil))
      rw [size] at e
      rw [e,size,full]
    rcases Nat.lt_trichotomy j k with h|h|h
    · rw [root_before P C (h.trans_eq sizeP.symm),widthP j h.le]
    · have e := root_at P C
      rw [sizeP] at e
      rw [h,e,sizeP,top]
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_lt h
      have hi : i < n-k-1 := by omega
      have e := root_below P C (hi.trans_eq sizeC.symm)
      rw [sizeP] at e
      rw [show k+i+1 = k+(i+1) from rfl,e,widthC i hi.le,inside i hi]

/-! ### The numbers |E_j| after a deletion -/

private theorem barrier_width (F : Forest) {j : ℕ} (hj : j ≤ nodes F) :
    j - width (Context.code F) j = Context.barrier F j := by
  rw [Context.code,width_profile _ hj]
  exact Nat.sub_sub_self (Profile.bounded _ j)

/-- If [j,m] is closed in F, then [i,j] is closed for every closed [i,m] with i ≤ j. -/
private theorem forest_nest (F : Forest) {j m : ℕ} (jm : j ≤ m) (hm : m ≤ nodes F)
    (h : m - width (Context.code F) m ≤ j) :
    m - width (Context.code F) m ≤ j - width (Context.code F) j := by
  rw [barrier_width F hm] at h ⊢
  rw [barrier_width F (jm.trans hm)]
  refine Context.barrier_le.mpr fun x y lt hy lo hi ↦ ?_
  have a := Context.active lt hy lo hi
  exact Context.active lt hy (a.trans_le h) (jm.trans hi)

private theorem back_iff (k b i : ℕ) : b ≤ Copy.skip k i ↔ Copy.back k b ≤ i := by
  unfold Copy.skip Copy.back
  split_ifs <;> omega

private theorem back_mono (k : ℕ) {b c : ℕ} (h : b ≤ c) : Copy.back k b ≤ Copy.back k c := by
  unfold Copy.back
  split_ifs <;> omega

private theorem skip_bound (k i : ℕ) : Copy.skip k i ≤ i+1 := by
  unfold Copy.skip
  split_ifs <;> omega

/-- The code that the library finds for a deletion is the code of a forest. -/
private theorem erased_forest (F : Forest) {k : ℕ} (pos : 0 < k) (hk : k < nodes F) :
    ∃ F' : Forest, Context.code F' = Copy.erase k (Context.code F) := by
  have cl := Context.code_length F
  have len : (Copy.erase k (Context.code F)).length = nodes F - 1 := by
    rw [Copy.length_erase,cl]
  have whole := Copy.erase_whole (Context.code_whole F) pos (hk.trans_eq cl.symm)
  have value : ∀ j, 0 < j → j ≤ nodes F - 1 → j - width (Copy.erase k (Context.code F)) j =
      Copy.back k (Copy.skip k j - width (Context.code F) (Copy.skip k j)) := by
    intro j hj hn
    have b := (back_iff k (Copy.skip k j - width (Context.code F) (Copy.skip k j)) j).mp
      (Nat.sub_le _ _)
    rw [Copy.width_erase hj (by omega)]
    omega
  obtain ⟨F',size,widths⟩ := forest_of_widths (nodes F - 1)
    (width (Copy.erase k (Context.code F)))
    (fun j hj ↦ Cuts.width_le whole (hj.trans_eq len.symm))
    (by have h := whole.2; rwa [len] at h)
    (fun j m jm hm h ↦ by
      rcases Nat.eq_zero_or_pos j with rfl|hj
      · exact h.trans (Nat.zero_le _)
      rw [value m (hj.trans_le jm) hm] at h ⊢
      rw [value j hj (jm.trans hm)]
      have b := skip_bound k m
      exact back_mono k (forest_nest F ((Copy.skip_strict k).monotone jm) (by omega)
        ((back_iff _ _ _).mpr h)))
  refine ⟨F',Context.ext_width (by rw [Context.code_length,size,len]) fun j hj ↦ ?_⟩
  rw [Context.code_length] at hj
  rw [width_gap F' hj,widths j (hj.trans_eq size)]

/-! ### Closed intervals and the relation `Wider` -/

/-- A forest D has at least the closed intervals of A, on the same gaps. -/
theorem wider_iff (A D : Forest) : Wider (Context.code A) (Context.code D) ↔
    nodes A = nodes D ∧ ∀ K, Closed A K → Closed D K := by
  have la := Context.code_length A
  have ld := Context.code_length D
  constructor
  · rintro ⟨len,le⟩
    have size : nodes A = nodes D := by omega
    refine ⟨size,fun K h ↦ ?_⟩
    obtain ⟨a,b,c⟩ := h
    have t := le K.hi (b.trans_eq la.symm)
    rw [width_gap A b,width_gap D (b.trans_eq size)] at t
    exact ⟨a,b.trans_eq size,c.trans t⟩
  · rintro ⟨size,h⟩
    refine ⟨by omega,fun j hj ↦ ?_⟩
    have hj' : j ≤ nodes A := hj.trans_eq la
    have own := Cuts.width_le (Context.code_whole A) hj
    rw [width_gap A hj'] at own ⊢
    rw [width_gap D (hj'.trans_eq size)]
    have closed : Closed A ⟨j - nodes (gapForest A j),j⟩ :=
      ⟨Nat.sub_le _ _,hj',show j - (j - nodes (gapForest A j)) ≤ nodes (gapForest A j) by omega⟩
    have t : j - (j - nodes (gapForest A j)) ≤ nodes (gapForest D j) := (h _ closed).2.2
    omega

private theorem code_of_closed {A D : Forest} (size : nodes A = nodes D)
    (h : ∀ i j, i ≤ j → j ≤ nodes A → (Closed A ⟨i,j⟩ ↔ Closed D ⟨i,j⟩)) :
    Context.code A = Context.code D := by
  have a := (wider_iff A D).mpr ⟨size,fun K c ↦ (h K.lo K.hi c.1 c.2.1).mp c⟩
  have d := (wider_iff D A).mpr
    ⟨size.symm,fun K c ↦ (h K.lo K.hi c.1 (c.2.1.trans_eq size.symm)).mpr c⟩
  exact Context.ext_width a.len fun j hj ↦
    le_antisymm (a.le j hj) (d.le j (hj.trans_eq a.len))

/-! ### The deletion of one gap in the library -/

private theorem deletes_of_code {F F' : Forest} {k : ℕ} (pos : 0 < k) (hk : k < nodes F)
    (e : Context.code F' = Copy.erase k (Context.code F)) : DeletesGap k F F' := by
  have cl := Context.code_length F
  have size : nodes F' + 1 = nodes F := by
    rw [← Context.code_length F',e,Copy.length_erase,cl]
    omega
  refine ⟨pos,hk,size,fun i j ij hj ↦ ?_⟩
  have mono : Copy.skip k i ≤ Copy.skip k j := (Copy.skip_strict k).monotone ij
  have top : Copy.skip k j ≤ nodes F := (skip_bound k j).trans (by omega)
  have key : j - i ≤ nodes (gapForest F' j) ↔
      Copy.skip k j - Copy.skip k i ≤ nodes (gapForest F (Copy.skip k j)) := by
    rcases Nat.eq_zero_or_pos j with rfl|hj'
    · obtain rfl := Nat.eq_zero_of_le_zero ij
      rw [Nat.sub_self,Nat.sub_self]
      exact iff_of_true (Nat.zero_le _) (Nat.zero_le _)
    have b := back_iff k (Copy.skip k j - nodes (gapForest F (Copy.skip k j))) i
    have c := (back_iff k (Copy.skip k j - nodes (gapForest F (Copy.skip k j))) j).mp
      (Nat.sub_le _ _)
    rw [← width_gap F' hj,e,Copy.width_erase hj' (by omega),width_gap F top]
    omega
  exact ⟨fun h ↦ ⟨mono,top,key.mp h.2.2⟩,fun h ↦ ⟨ij,hj,key.mpr h.2.2⟩⟩

/-- The deletion of the page is the deletion of the library. -/
theorem deletesGap_iff {F F' : Forest} {k : ℕ} : DeletesGap k F F' ↔
    0 < k ∧ k < nodes F ∧ Context.code F' = Copy.erase k (Context.code F) := by
  refine ⟨fun h ↦ ⟨h.1,h.2.1,?_⟩,fun ⟨pos,hk,e⟩ ↦ deletes_of_code pos hk e⟩
  obtain ⟨D,e⟩ := erased_forest F h.1 h.2.1
  have d := deletes_of_code h.1 h.2.1 e
  have size : nodes F' = nodes D := Nat.succ.inj (h.2.2.1.trans d.2.2.1.symm)
  rw [← e]
  exact code_of_closed size fun i j ij hj ↦
    (h.2.2.2 i j ij hj).trans (d.2.2.2 i j ij (hj.trans_eq size)).symm

/-- **The result of a deletion is a forest with one vertex less**, Section 4.3. -/
theorem exists_deletion (F : Forest) {k : ℕ} (pos : 0 < k) (hk : k < nodes F) :
    ∃ F' : Forest, DeletesGap k F F' := by
  obtain ⟨F',e⟩ := erased_forest F pos hk
  exact ⟨F',deletesGap_iff.mpr ⟨pos,hk,e⟩⟩

theorem gain_eq (F : Forest) {k : ℕ} (hk : k < nodes F) :
    Copy.gain root8 k (Context.code F) = gapFactor F k := by
  have low : Copy.low root8 = χ := by
    rw [← Copy.joint_empty root_ok,rate_z]
    rfl
  have iff : 1 ≤ nodes (gapForest F (k+1)) ↔ Closed F ⟨k,k+1⟩ := by
    constructor
    · intro h
      exact ⟨Nat.le_succ k,hk,show k+1-k ≤ nodes (gapForest F (k+1)) by omega⟩
    · intro h
      have t : k+1-k ≤ nodes (gapForest F (k+1)) := h.2.2
      omega
  rw [Copy.gain,gapFactor,Copy.high,low,width_gap F hk]
  by_cases c : Closed F ⟨k,k+1⟩
  · rw [ite_eq_left c,ite_eq_left (iff.mpr c)]
  · rw [ite_eq_right c,ite_eq_right (fun h ↦ c (iff.mp h))]

/-! ### Lists of deletions -/

/-- **The deletions of the page are the deletions of the library**, with the same factors. -/
theorem deletions_eq {F D : Forest} {ks : List ℕ} {f : ℝ} (h : Deletions F ks D f) :
    Copy.inner (Context.code F) ks = true ∧
      Context.code D = Copy.erases (Context.code F) ks ∧
        f = Copy.product root8 (Context.code F) ks := by
  induction ks generalizing F f with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,rfl,rfl⟩
  | cons k ks ih =>
    obtain ⟨F₁,f₁,del,rest,eq⟩ := h
    obtain ⟨pos,hk,e⟩ := deletesGap_iff.mp del
    obtain ⟨ok,code,prod⟩ := ih rest
    rw [e] at ok code prod
    refine ⟨?_,code,?_⟩
    · rw [Copy.inner,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨pos,hk.trans_eq (Context.code_length F).symm⟩,ok⟩
    · rw [eq,prod,← gain_eq F hk,mul_comm]
      rfl

/-- Every list of inner gaps can be deleted. -/
theorem exists_deletions (F : Forest) {ks : List ℕ}
    (ok : Copy.inner (Context.code F) ks = true) : ∃ D f, Deletions F ks D f := by
  induction ks generalizing F with
  | nil => exact ⟨F,1,rfl,rfl⟩
  | cons k ks ih =>
    rw [Copy.inner,Bool.and_eq_true,decide_eq_true_eq] at ok
    have hk : k < nodes F := ok.1.2.trans_eq (Context.code_length F)
    obtain ⟨F₁,del⟩ := exists_deletion F ok.1.1 hk
    have next := ok.2
    rw [← (deletesGap_iff.mp del).2.2] at next
    obtain ⟨D,f,rest⟩ := ih F₁ next
    exact ⟨D,_,F₁,f,del,rest,rfl⟩

/-- info: 'PaperLower.deletesGap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deletesGap_iff
/-- info: 'PaperLower.exists_deletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_deletion
/-- info: 'PaperLower.deletions_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deletions_eq

end
end PaperLower
