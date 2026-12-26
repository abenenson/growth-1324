module

public import Growth1324.Lower.Finite.Jumps.MarkedExtension

/-! # Two consecutive strict jumps

The same pairs of disjoint intervals arise whether the first or
last interval is selected first. Their weights and their labels
at the two ends are unchanged, even when the intervals touch.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset Motif.Context
noncomputable section

variable {p : Code} {i j : ℕ} {x y : Index}

def through (p : Code) (j : ℕ) := (jumps p).filter (fun t ↦ t.1 ≤ j)

theorem jumps_take (p : Code) (i : ℕ) : jumps (p.take i) = through p i := by
  ext t
  rw [through,mem_filter,mem_iff,mem_iff,List.length_take]
  by_cases h : t.1 ≤ i
  · have e : width (p.take i) t.1 = width p t.1 := by
      generalize t.1 = k at *
      cases k with
      | zero => rfl
      | succ k => simp [width,List.getElem?_take_of_lt (show k < i from h)]
    rw [e]
    omega
  omega

theorem under (h : x ∈ through p i) : x.1 ≤ i ∧ x.2 ≤ x.1 := by
  obtain ⟨hx,he⟩ := mem_filter.mp h
  exact ⟨he,(bounds hx).2.2.2⟩

theorem label_take (h : x ∈ through p i) : label (p.take i) x = label p x := by
  obtain ⟨a,b⟩ := under h
  simp only [label,part,List.drop_take,List.take_take,min_eq_left (by omega : x.1-x.2 ≤ i-x.2)]

theorem before_take (h : x ∈ through p i) : before (p.take i) x = before p x := by
  have e := (from_lt (mem_filter.mp h).1).le.trans (under h).1
  rw [before,List.take_take,min_eq_left e]
  rfl

theorem pairs {R : Type} [AddCommMonoid R] (p : Code) (F : Index → Index → R) :
    (∑ x ∈ jumps p, ∑ y ∈ behind p x.1, F x y) =
    ∑ y ∈ jumps p, ∑ x ∈ through p (fromGap y), F x y := by
  simp only [behind,through,sum_filter]
  rw [sum_comm]

theorem shift_back {R : Type} [AddCommMonoid R] (p : Code) (i : ℕ)
    (F : Code → Code → R) :
    (∑ y ∈ jumps (suffix p i), F (label (suffix p i) y) (before (suffix p i) y)) =
      ∑ y ∈ behind p i, F (label p y) (suffix (before p y) i) := by
  rw [← map_behind,sum_image (offset_inj i).injOn]
  exact sum_congr rfl fun y hy ↦ by rw [offset_label hy,offset_before hy]

theorem shift_front {R : Type} [AddCommMonoid R] (p : Code) (i : ℕ)
    (F : Code → Code → R) :
    (∑ x ∈ jumps (p.take i), F (label (p.take i) x) (rest (p.take i) x)) =
      ∑ x ∈ through p i, F (label p x) (suffix (p.take i) x.1) := by
  rw [jumps_take]
  exact sum_congr rfl fun x hx ↦ by rw [label_take hx]; rfl

def prefixes (p : Code) := (range p.length).sigma (fun i ↦ cuts (suffix p i))

def start (t : Index) : Index := ⟨fromGap t,t.1-t.2⟩
def finish (t : Index) : Index := ⟨t.1+max 1 t.2,if t.2 = 0 then t.1+1 else t.1⟩

theorem prefix_iff : x ∈ prefixes p ↔
    x.1 < p.length ∧ x.2 ≤ p.length-x.1 ∧ x.2 ≤ width p (x.1+x.2) := by
  rw [prefixes,mem_sigma,cuts,mem_filter,mem_range,mem_range,suffix,length_part]
  by_cases h : x.2 ≤ p.length-x.1
  · rw [width_part _ _ _ _ h]
    omega
  omega

theorem finish_ok (h : x ∈ prefixes p) : finish x ∈ jumps p := by
  obtain ⟨a,b,c⟩ := prefix_iff.mp h
  rw [mem_iff]
  simp only [finish]
  split
  · omega
  rw [max_eq_right (show 1 ≤ x.2 by omega)]
  omega

theorem start_ok (h : x ∈ jumps p) : start x ∈ prefixes p := by
  obtain ⟨a,b,c,d⟩ := bounds h
  rw [prefix_iff]
  simp only [start,fromGap]
  by_cases e : x.2 = x.1
  · omega
  rw [min_eq_left (by omega : x.2 ≤ x.1-1),Nat.add_sub_of_le d]
  omega

theorem start_finish (x : Index) : start (finish x) = x := by
  rcases x with ⟨j,k⟩
  simp only [start,finish,fromGap]
  split <;> congr 1 <;> omega

theorem finish_start (h : x ∈ jumps p) : finish (start x) = x := by
  obtain ⟨a,b,c,d⟩ := bounds h
  rcases x with ⟨j,k⟩
  simp only [start,finish,fromGap] at *
  by_cases e : j-k = 0 <;> simp only [e,ite_true,ite_false] <;> congr 1 <;> omega

theorem finish_label (h : x ∈ prefixes p) :
    label p (finish x) = (suffix p x.1).take x.2 := by
  obtain ⟨a,b,c⟩ := prefix_iff.mp h
  by_cases e : x.2 = 0
  · simp [label,finish,e,part,clip]
  have w : 1 ≤ x.2 := by omega
  have aux : (suffix p x.1).take x.2 = part (suffix p x.1) 0 x.2 := by
    simpa [Normal,suffix,part] using ((normal_part p x.1 p.length).take x.2).symm
  rw [aux,nested (Nat.zero_le _) b,Nat.add_zero]
  simp only [label,finish,ite_eq_right e,max_eq_right w]

theorem group {R : Type} [AddCommMonoid R] (p : Code) (F : Code → Code → R) :
    (∑ t ∈ jumps p, F (label p t) (before p t)) =
    ∑ i ∈ range p.length, ∑ k ∈ cuts (suffix p i),
      F ((suffix p i).take k) (p.take i) := by
  rw [← sum_sigma (s := range p.length) (t := fun i ↦ cuts (suffix p i))
    (f := fun x : Index ↦ F ((suffix p x.1).take x.2) (p.take x.1))]
  symm
  refine sum_bij' (fun x _ ↦ finish x) (fun y _ ↦ start y)
    (fun _ hx ↦ finish_ok hx) (fun _ hy ↦ start_ok hy)
    (fun x _ ↦ start_finish x) (fun _ hy ↦ finish_start hy) ?_
  intro x hx
  have h : fromGap (finish x) = x.1 := congrArg Sigma.fst (start_finish x)
  rw [finish_label hx,before,h]

end
end Domino.Checker.Direct.Cuts.Jump
