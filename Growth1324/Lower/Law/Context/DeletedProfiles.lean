module

public import Growth1324.Lower.Law.Context.OpenAncestors

/-! # Profiles after deletion with promotion

The only retained vertices whose preceding sibling lists can change
are roots of the retained forest. These see all its preceding vertices.
Consequently promotion agrees with clipping the permutation profile.
-/
@[expose] public section
namespace Domino.Motif.Context
open Checker Checker.Direct Checker.Direct.Cuts Forest

variable {a f g : Forest} {i j : ℕ}

def trim (n : ℕ) (f : Forest) := promote^[n] f

theorem trim_promotes (n : ℕ) (f : Forest) : Promotes f (trim n f) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [trim,Function.iterate_succ_apply']
    exact .step ih

theorem trim_nodes (n : ℕ) (f : Forest) : nodes (trim n f) = nodes f - n := by
  have h (a : Forest) : nodes (promote a) = nodes a - 1 := by
    cases a <;> simp [promote,nodes,nodes_join]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trim,Function.iterate_succ_apply',h,← trim,ih]
    omega

theorem root_entry {b : Bool} (e : (scan b a f)[i]? = some (true,g)) :
    b = true ∧ nodes g = nodes a+i := by
  induction f generalizing b a i with
  | nil => simp [scan] at e
  | node c f hc hf =>
    rw [scan] at e
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at e
      simp [e.1,e.2]
    | succ i =>
      rw [List.getElem?_cons_succ] at e
      by_cases h : i < nodes c
      · rw [List.getElem?_append_left (by simpa [scan_length] using h)] at e
        exact False.elim (Bool.false_ne_true (hc e).1)
      rw [List.getElem?_append_right (by simpa [scan_length] using le_of_not_gt h),
        scan_length] at e
      obtain ⟨u,v⟩ := hf e
      rw [nodes_join,nodes,nodes] at v
      exact ⟨u,by omega⟩

theorem trace_width {x : Entry} (e : (trace f)[i]? = some x) :
    width (code f) i = nodes x.2 := by
  have hi : i < nodes f := by
    obtain ⟨t,_⟩ := List.getElem?_eq_some_iff.mp e
    simpa [trace,scan_length] using t
  apply gap_width
  rw [List.getElem?_append_left (by rwa [gap_length]),gaps,List.getElem?_map,e]
  rfl

theorem clipped (h : Promotes f g) :
    part (code f) (nodes f - nodes g) (nodes f) = code g := by
  have le := h.le
  have len : (part (code f) (nodes f - nodes g) (nodes f)).length = nodes g := by
    rw [length_part,code_length]
    omega
  refine ext_width (len.trans (code_length g).symm) fun i hi ↦ ?_
  rw [len] at hi
  rw [width_part _ _ _ _ (by omega)]
  rcases hi.eq_or_lt with rfl|hi
  · have ef := (code_whole f).2
    have eg := (code_whole g).2
    rw [code_length] at ef eg
    rw [Nat.sub_add_cancel le,ef,eg,min_eq_right le]
  obtain ⟨x,y,hx,hy,hp,eq⟩ := entry h hi
  rw [trace_width hx,trace_width hy]
  have hs : nodes x.2 ≤ i := by
    rw [← trace_width hx,code,width_profile _ hi.le]
    exact Nat.sub_le _ _
  have he := hp.le
  rcases x with ⟨b,p⟩
  cases b with
  | false =>
    rw [eq rfl]
    exact min_eq_left hs
  | true =>
    have t := (root_entry hx).2
    simp only [nodes,zero_add] at t
    change min (nodes y.2) i = nodes p
    change nodes p ≤ nodes y.2 at he
    omega

theorem trim_code (h : i ≤ nodes f) :
    part (code f) i (nodes f) = code (trim i f) := by
  have e := clipped (trim_promotes i f)
  rwa [trim_nodes,Nat.sub_sub_self h] at e

theorem part_part {p : Code} {l : ℕ} (li : l ≤ i) (ij : i ≤ j) (hj : j ≤ p.length) :
    part (part p l j) (i-l) (j-l) = part p i j := by
  have len : (part (part p l j) (i-l) (j-l)).length = j-i := by
    rw [length_part,length_part]
    omega
  refine ext_width (by rw [len,length_part]; omega) fun k hk ↦ ?_
  rw [len] at hk
  rw [width_part _ _ _ _ (by omega),width_part _ _ _ _ (by omega),
    width_part _ _ _ _ hk,show l+(i-l+k) = i+k by omega]
  omega

theorem jump (e : (gaps f ++ [f])[j]? = some g) (h : i ≤ j) :
    part (code f) (floorGap (code f) i j) j =
      code (trim (nodes g - (j-i)) g) := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp e
  rw [List.length_append,gap_length,List.length_singleton] at hi
  have hj : j ≤ (code f).length := by rw [code_length]; omega
  have le : nodes g ≤ j := by have := gap_barrier e; omega
  let l := j - width (code f) j
  let d := floorGap (code f) i j
  have hl : l ≤ d := le_max_right ..
  have hd : d ≤ j := max_le h (Nat.sub_le ..)
  have eq : d-l = nodes g - (j-i) := by
    unfold d l floorGap
    rw [gap_width e]
    omega
  have len : j-l = nodes g := by unfold l; rw [gap_width e]; omega
  rw [← part_part hl hd hj,eq,len,show part (code f) l j = code g from gap_part e,
    trim_code (Nat.sub_le ..)]

/-- The entry used in an actual schedule is the clipped profile of
the retained sibling forest, including tied roots and the final gap. -/
theorem schedule_placement (e : (gaps f ++ [f])[j]? = some g) (h : i ≤ j) (c : Forest) :
    place (code f) c (floorGap (code f) i j) j =
      allAt (code (trim (nodes g - (j-i)) g)) c := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp e
  rw [List.length_append,gap_length,List.length_singleton] at hi
  rw [← jump e h]
  exact (all_part (code f) c (l := floorGap (code f) i j) (m := j)
    (max_le h (Nat.sub_le ..)) (by rw [code_length]; omega)).symm

end Domino.Motif.Context
