module

public import Growth1324.Lower.Finite.Blocks.ReversedBlocks

/-! # Restricting ordinary jumps to prescribed cuts

Forcing a visit to a gap removes exactly the increments that straddle
the cut. Jumps ending at the cut and jumps starting there remain on
opposite sides. Their two word sums therefore factor. No factor is
charged per prescribed visit.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset
noncomputable section

variable {p : Code} {g : ℕ} {r : ℝ} {i : ℕ}

def atCut (z d : ℝ) (p : Code) (i : ℕ) (F : Test) :=
  read z d (suffix p i) (fun xs ↦ read z d (p.take i) (fun ys ↦ F (xs ++ ys)))

theorem read_pos (hr : SmallRoot g r) (p : Code) {F : Test} (h : ∀ w, 0 ≤ F w) :
    0 ≤ read (rate g) (den g r) p F := by
  rw [← read_zero (rate g) (den g r) p]
  exact read_mono hr _ h

theorem push_pos (hr : SmallRoot g r) {F : Test} (h : ∀ w, 0 ≤ F w) (a : Code) :
    ∀ w, 0 ≤ push (rate g) (den g r) a F w :=
  fun _ ↦ add_nonneg (mul_nonneg
    (div_nonneg (Wider.retain_nn ..) (positive hr).2.le) (h _)) (h _)

theorem cut_expand (z d : ℝ) (p : Code) (i : ℕ) (F : Test) :
    atCut z d p i F = read z d (p.take i) F + ∑ t ∈ behind p i,
      atCut z d (before p t) i (push z d (label p t) F) := by
  rw [atCut,read_last,← map_behind,sum_image (offset_inj i).injOn]
  simp only [List.nil_append]
  congr 1
  refine sum_congr rfl fun t ht ↦ ?_
  have e : (before p (offset i t)).take i = p.take i := by
    rw [before,List.take_take,offset_from (bounds ht).1,min_eq_left (by omega)]
  rw [atCut,e,offset_label ht,offset_before ht]
  apply congrArg (read _ _ _)
  funext xs
  simp only [push,read_add,read_mul,List.cons_append]

theorem two_parts (p : Code) (i : ℕ) {f : Index → ℝ} (hf : ∀ t, 0 ≤ f t) :
    (∑ t ∈ through p i, f t) + ∑ t ∈ behind p i, f t ≤ ∑ t ∈ jumps p, f t := by
  have dis : Disjoint (through p i) (behind p i) := by
    rw [disjoint_left]
    intro t h k
    obtain ⟨ht,a⟩ := mem_filter.mp h
    have b := (mem_filter.mp k).2
    have := from_lt ht
    omega
  rw [← sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg
    (union_subset (filter_subset ..) (filter_subset ..)) (fun _ _ _ ↦ hf _)

theorem cut_le (hr : SmallRoot g r) (p : Code) (i : ℕ) {F : Test} (h : ∀ w, 0 ≤ F w) :
    atCut (rate g) (den g r) p i F ≤ read (rate g) (den g r) p F := by
  induction p using WellFounded.induction (measure (fun a : Code ↦ a.length)).wf generalizing F with
  | h p ih =>
    rw [cut_expand,read_last _ _ (p.take i),read_last _ _ p,jumps_take,add_assoc]
    refine add_le_add le_rfl (le_trans ?_
      (two_parts p i fun t ↦ read_pos hr (before p t) (push_pos hr h (label p t))))
    refine add_le_add (sum_le_sum fun t ht ↦ ?_) (sum_le_sum fun t ht ↦ ?_)
    · rw [label_take ht,before_take ht]
    exact ih _ (shorter (mem_filter.mp ht).1).2 (push_pos hr h _)

open Motif Motif.Context Forest

theorem promote_join (f a : Forest) : Promotes (f.join a) a := by
  induction f using WellFounded.induction (measure nodes).wf with
  | h f ih =>
    cases f with
    | nil => exact .refl _
    | node c f =>
      have e : promote ((Forest.node c f).join a) = (promote (.node c f)).join a := by
        rw [join,promote,promote,join_assoc]
      have h := Promotes.step (Promotes.refl ((Forest.node c f).join a))
      rw [e] at h
      exact h.trans (ih _ (promote_lt (by simp)))

theorem suffix_join (f a : Forest) :
    suffix (code (f.join a)) (nodes f) = code a := by
  have e := clipped (promote_join f a)
  rw [nodes_join,Nat.add_sub_cancel] at e
  rwa [suffix,code_length,nodes_join]

theorem take_join (f a : Forest) : (code (f.join a)).take (nodes f) = code f := by
  have e : ((code (f.join a)).take (nodes f)).length = nodes f := by
    rw [List.length_take,code_length,nodes_join]
    omega
  refine ext_width (e.trans (code_length f).symm) fun j hj ↦ ?_
  rw [e] at hj
  have same : width ((code (f.join a)).take (nodes f)) j = width (code (f.join a)) j := by
    cases j with
    | zero => rfl
    | succ j => simp [width,List.getElem?_take_of_lt (show j < nodes f from hj)]
  rw [same]
  rcases hj.eq_or_lt with rfl|lt
  · have b := boundary f a
    rw [Context.code,width_profile _ (by rw [nodes_join]; omega),← barrier,b,Nat.sub_zero]
    have e' := (code_whole f).2
    rw [code_length] at e'
    exact e'.symm
  have h : j < (gaps f).length := by rwa [gap_length]
  have ea : (gaps (f.join a) ++ [f.join a])[j]? = some (gaps f)[j] := by
    rw [gaps_join,List.append_assoc,List.getElem?_append_left h,List.getElem?_eq_getElem h]
  have ef : (gaps f ++ [f])[j]? = some (gaps f)[j] := by
    rw [List.getElem?_append_left h,List.getElem?_eq_getElem h]
  rw [gap_width ea,gap_width ef]

/-- Fixed boundaries are recoverable without a factor per piece. -/
theorem concat_le (hr : SmallRoot g r) (f a : Forest) {F : Test} (h : ∀ w, 0 ≤ F w) :
    read (rate g) (den g r) (code a) (fun xs ↦
      read (rate g) (den g r) (code f) (fun ys ↦ F (xs ++ ys))) ≤
    read (rate g) (den g r) (code (f.join a)) F := by
  simpa only [atCut,take_join,suffix_join] using cut_le hr (code (f.join a)) (nodes f) h

/-- Input pieces in generation order, from the terminal end. -/
def combine : List Forest → Forest
  | [] => .nil
  | a::l => (combine l).join a

def visits (z d : ℝ) : List Forest → Test → ℝ
  | [], F => F []
  | a::l, F => read z d (code a) (fun xs ↦ visits z d l (fun ys ↦ F (xs ++ ys)))

theorem visits_le (hr : SmallRoot g r) (l : List Forest) {F : Test} (h : ∀ w, 0 ≤ F w) :
    visits (rate g) (den g r) l F ≤ read (rate g) (den g r) (code (combine l)) F := by
  induction l generalizing F with
  | nil =>
    rw [visits,read_last]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ read_pos hr _ (push_pos hr h _))
  | cons a l ih =>
    rw [visits,combine]
    exact le_trans (read_mono hr _ (fun xs ↦ ih (fun ys ↦ h (xs ++ ys)))) (concat_le hr _ _ h)

theorem visits_pos (hr : SmallRoot g r) (l : List Forest) {F : Test} (h : ∀ w, 0 ≤ F w) :
    0 ≤ visits (rate g) (den g r) l F := by
  induction l generalizing F with
  | nil => exact h []
  | cons _ _ ih => exact read_pos hr _ fun _ ↦ ih fun _ ↦ h _

theorem visits_joint (hr : SmallRoot g r) (l k : List Forest) :
    visits (rate g) (den g r) l (fun xs ↦ visits (rate g) (den g r) k
        (align (rate g) (den g r) xs)) ≤
      joint (rate g) (code (combine l)) (code (combine k)) := by
  have nn (xs ys : List Code) : 0 ≤ align (rate g) (den g r) xs ys :=
    along_nn (Wider.interaction_nn hr)
      (div_nonneg (inv_nonneg.mpr (positive hr).1.le) (positive hr).2.le) _ _
  rw [← match_joint hr (code_whole _) (code_whole _).1,matched]
  exact (visits_le hr l (fun xs ↦ visits_pos hr k (nn xs))).trans
    (read_mono hr _ (fun xs ↦ visits_le hr k (nn xs)))

end
end Domino.Checker.Direct.Cuts.Jump
