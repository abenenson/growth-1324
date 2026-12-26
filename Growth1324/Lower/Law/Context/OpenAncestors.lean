module

public import Growth1324.Lower.JoiningCell.GapSchedules
public import Growth1324.Lower.Law.Context.PromotedSuffix

/-! # Open ancestors at cuts in a forest traversal

A cut between whole trees has no open ancestor. A cut inside the children
retains their cut shifted by the length of the previous trees and the
new root. Ranks use postorder as input and preorder as output.
-/
@[expose] public section
namespace Domino.Motif.Context
open Checker Checker.Direct Checker.Direct.Cuts Forest

variable {a c f : Forest} {j i : ℕ}

noncomputable def barrier (f : Forest) := Profile.cut (cell f rfl)

theorem barrier_le {d : ℕ} :
    barrier f j ≤ d ↔ ∀ x y, x < y → y < nodes f →
      rank f y < j → j ≤ rank f x → rank f y < d := by
  rw [barrier,Profile.cut_le]
  constructor
  · intro h x y lt hy
    exact h ⟨x,lt.trans hy⟩ ⟨y,hy⟩ lt
  exact fun h x y lt ↦ h x.val y.val lt y.isLt

theorem active {x y : ℕ} (e : x < y) (hy : y < nodes f)
    (lo : rank f y < j) (hi : j ≤ rank f x) : rank f y < barrier f j :=
  (barrier_le.mp le_rfl) x y e hy lo hi

theorem boundary (a f : Forest) : barrier (a.join f) (nodes a) = 0 := by
  refine Nat.eq_zero_of_le_zero (barrier_le.mpr ?_)
  intro x y e hy lo hi
  by_cases h : x < nodes a
  · rw [rank_join_left h] at hi
    exact False.elim ((rank_lt h).not_ge hi)
  rw [show y = nodes a + (y - nodes a) by omega,rank_join_right] at lo
  omega

private theorem child (a f : Forest) (h : i < nodes c) :
    rank (a.join (.node c f)) (nodes a+i) = nodes a + 1 + rank c i := by
  rw [rank_join_right,child_rank h]
  omega

theorem root_open (a f : Forest) (h : j < nodes c) :
    nodes a + 1 ≤ barrier (a.join (.node c f)) (nodes a+1+j) := by
  obtain ⟨x,hx⟩ := (cell c rfl).val.surjective ⟨j,h⟩
  have e : rank c x.val = j := congrArg Fin.val hx
  have he : rank (a.join (.node c f)) (nodes a + nodes c) = nodes a := by
    rw [rank_join_right,first_rank,add_zero]
  have hh := x.isLt
  have le := active (f := a.join (.node c f)) (x := nodes a+x.val) (y := nodes a+nodes c)
    (j := nodes a+1+j) (by omega) (by rw [nodes_join,nodes]; omega)
    (by rw [he]; omega) (by rw [child a f hh,e])
  rwa [he] at le

theorem inside (a f : Forest) (h : j < nodes c) :
    barrier (a.join (.node c f)) (nodes a+1+j) = nodes a+1+barrier c j := by
  apply le_antisymm
  · refine barrier_le.mpr ?_
    intro x y lt _ lo hi
    by_cases e : x < nodes a
    · rw [rank_join_left e] at hi
      have := rank_lt e
      omega
    by_cases gt : nodes a + nodes c < y
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show nodes a + (nodes c + 1) ≤ y by omega)
      rw [Nat.add_assoc,rank_join_right,next_rank] at lo
      omega
    by_cases eq : y = nodes a + nodes c
    · rw [eq,rank_join_right,first_rank]; omega
    obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (show nodes a ≤ x by omega)
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show nodes a ≤ y by omega)
    have hp : p < nodes c := by omega
    have hq : q < nodes c := by omega
    rw [child _ _ hq] at lo ⊢
    rw [child _ _ hp] at hi
    have := active (x := p) (j := j) (by omega) hq (by omega) (by omega)
    omega
  have hr := root_open a f h
  suffices barrier c j ≤ barrier (a.join (.node c f)) (nodes a+1+j) - (nodes a+1) by omega
  apply barrier_le.mpr
  intro x y lt hy lo hi
  have e := active (x := nodes a+x) (y := nodes a+y) (f := a.join (.node c f))
    (j := nodes a+1+j) (by omega) (by rw [nodes_join,nodes]; omega)
    (by rw [child _ _ hy]; omega) (by rw [child _ _ (lt.trans hy)]; omega)
  rw [child _ _ hy] at e
  omega

theorem scan_barrier (a f : Forest) {g : Forest} {i : ℕ}
    (e : ((scan true a f).map Prod.snd)[i]? = some g) :
    barrier (a.join f) (nodes a+i) + nodes g = nodes a+i := by
  induction f generalizing a i with
  | nil => simp [scan] at e
  | node c f hc hf =>
    rw [scan,List.map_cons,List.map_append,forget _ c] at e
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at e
      rw [Nat.add_zero,boundary,zero_add,e]
    | succ i =>
      rw [List.getElem?_cons_succ] at e
      by_cases h : i < nodes c
      · rw [List.getElem?_append_left (by simpa [scan_length] using h)] at e
        have he := hc .nil e
        simp only [join,nodes,zero_add] at he
        rw [show nodes a + (i+1) = nodes a+1+i by omega,inside a f h]
        omega
      rw [List.getElem?_append_right (by simpa [scan_length] using le_of_not_gt h),
        List.length_map,scan_length] at e
      have he := hf (a.join (.node c .nil)) e
      rw [join_assoc,show (Forest.node c .nil).join f = .node c f by rfl,
        nodes_join,show nodes (.node c .nil) = nodes c + 1 by simp [nodes],
        show nodes a + (nodes c + 1) + (i - nodes c) = nodes a + (i+1) by omega] at he
      exact he

theorem gap_barrier {g : Forest} (e : (gaps f ++ [f])[i]? = some g) :
    barrier f i + nodes g = i := by
  by_cases h : i < nodes f
  · rw [List.getElem?_append_left (by simpa [gap_length] using h)] at e
    simpa only [join,nodes,zero_add] using scan_barrier .nil f e
  rw [List.getElem?_append_right (by simpa [gap_length] using le_of_not_gt h),gap_length] at e
  have hi := List.getElem?_eq_some_iff.mp e
  have le := hi.choose
  simp only [List.length_singleton] at le
  have eq : i = nodes f := by omega
  subst i
  simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at e
  have z := boundary f .nil
  rw [join_nil] at z
  rw [z,zero_add,e]

/-- Actual profile read off the cell permutation. -/
noncomputable def code (f : Forest) := profile (cell f rfl)

theorem code_length (f : Forest) : (code f).length = nodes f := profile_length _

theorem code_whole (f : Forest) : Whole (code f) := profile_whole _

theorem gap_width {g : Forest} (e : (gaps f ++ [f])[i]? = some g) :
    width (code f) i = nodes g := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp e
  rw [List.length_append,gap_length,List.length_singleton] at hi
  rw [code,width_profile _ (by omega)]
  have h := gap_barrier e
  unfold barrier at h
  omega

theorem ext_width {p q : Code} (e : p.length = q.length)
    (he : ∀ i ≤ p.length, width p i = width q i) : p = q := by
  refine List.ext_getElem e fun i hi hj ↦ ?_
  simpa [width,hi,hj] using he (i+1) hi

/-- Every available interval ends in exactly the profile of the complete
sibling forest recorded by the sampler at that gap. -/
theorem gap_part {g : Forest} (e : (gaps f ++ [f])[i]? = some g) :
    part (code f) (i - width (code f) i) i = code g := by
  obtain ⟨u,hu,he⟩ := contained f e
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp e
  rw [List.length_append,gap_length,List.length_singleton] at hi
  rw [gap_width e,show i - nodes g = u.length by omega]
  have len : (part (code f) u.length i).length = nodes g := by
    rw [length_part,code_length]
    omega
  refine ext_width (len.trans (code_length g).symm) fun j hj ↦ ?_
  rw [len] at hj
  rw [width_part _ _ _ _ (by omega)]
  rcases hj.eq_or_lt with rfl|lt
  · rw [hu,gap_width e,min_self]
    have last := (code_whole g).2
    rw [code_length] at last
    exact last.symm
  have h : j < (gaps g).length := by rwa [gap_length]
  have eg : (gaps g ++ [g])[j]? = some (gaps g)[j] := by
    rw [List.getElem?_append_left h,List.getElem?_eq_getElem h]
  have ef : (gaps f ++ [f])[u.length+j]? = some (gaps g)[j] := by
    rw [← List.getElem?_take_of_lt (show u.length+j < i by omega),he,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem h]
  rw [gap_width eg,gap_width ef]
  have := gap_barrier eg
  omega

end Domino.Motif.Context
