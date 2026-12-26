import Growth1324.Upper.Reader.Contour
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.EquivFin

open Contour
namespace Sites

def next (s : Stack) (b : Bool) := if b then push s else pop s

def readWord (s : Stack) (w : Word) := w.foldl next s

theorem appendWord (s : Stack) (a b : Word) :
    readWord s (a ++ b) = readWord (readWord s a) b := by
  exact List.foldl_append

/-- The slack is twice the number of opens minus the word length.
It counts younger pending opens. -/
def Younger (u v : Word) :=
  size u < size v ∧ 2 * size u + v.length < 2 * size v + u.length

def Good (s : Stack) := s.Pairwise Younger ∧ ∀ w ∈ s, w.length ≤ 2 * size w

theorem goodEmpty : Good [] := by
  simp [Good]

theorem goodPush {s} (g : Good s) : Good (push s) := by
  obtain ⟨a,b⟩ := g
  unfold push grow
  rw [Good, List.pairwise_cons, List.pairwise_map]
  refine ⟨⟨?_,a.imp ?_⟩,?_⟩
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    have h := b u hu
    simp only [Younger, sizeO, List.length_append, List.length_nil, List.length_cons,
      show size [] = 0 from rfl]
    omega
  · intro u v h
    unfold Younger at *
    simp only [sizeO, List.length_append, List.length_cons, List.length_nil]
    omega
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Nat.zero_le _
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
  have h := b u hu
  simp only [sizeO, List.length_append, List.length_cons, List.length_nil]
  omega

theorem goodPop {s} (g : Good s) : Good (pop s) := by
  cases s with
  | nil => exact goodEmpty
  | cons a l =>
    obtain ⟨p,b⟩ := g
    obtain ⟨x,y⟩ := List.pairwise_cons.mp p
    change Good (grow false l)
    unfold grow
    rw [Good, List.pairwise_map]
    constructor
    · apply y.imp
      intro u v h
      unfold Younger at *
      simp only [sizeC, List.length_append, List.length_cons, List.length_nil]
      omega
    intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    have h := (x u hu).2
    have j := b a List.mem_cons_self
    simp only [sizeC, List.length_append, List.length_cons, List.length_nil]
    omega

theorem noYoung {w : Word} {s : Stack} (p : (w::s).Pairwise Younger)
    (h : ¬ size w < 10) : keep s = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro u hu
  obtain ⟨m,b⟩ := List.mem_filter.mp hu
  have a := ((List.pairwise_cons.mp p).1 u m).1
  have c : size u < 10 := of_decide_eq_true b
  omega

theorem initial {s : Stack} (p : s.Pairwise Younger) : ∃ t, s = keep s ++ t := by
  induction s with
  | nil => exact ⟨[],rfl⟩
  | cons w s ih =>
    by_cases h : size w < 10
    · obtain ⟨t,ht⟩ := ih (List.pairwise_cons.mp p).2
      refine ⟨t,?_⟩
      have e : keep (w::s) = w::keep s := by simp [keep,h]
      rw [e,List.cons_append]
      exact congrArg (w :: ·) ht
    have e : keep (w::s) = keep s := by simp [keep,h]
    exact ⟨w::s,by rw [e,noYoung p h,List.nil_append]⟩

theorem projectOpen (s : Stack) : keep (push s) = O (keep s) := by
  have e : age s = age (keep s) := by
    induction s with
    | nil => rfl
    | cons w s ih =>
      by_cases h : size w < 10
      · simp [keep, age, grow] at ih
        simp [keep, age, grow, h, List.filter_cons, ih]
      have hn : ¬size (w ++ [true]) < 10 := by rw [sizeO]; omega
      simpa [keep, age, grow, h, hn] using ih
  change [] :: age s = [] :: age (keep s)
  rw [e]

theorem projectClose {s} (p : s.Pairwise Younger) : keep (pop s) = C (keep s) := by
  have e (l : Stack) : keep (grow false l) = grow false (keep l) := by
    induction l with
    | nil => rfl
    | cons w l ih =>
      by_cases h : size w < 10 <;> simp [keep,grow,sizeC,h] at ih ⊢ <;> exact ih
  cases s with
  | nil => rfl
  | cons w l =>
    change keep (grow false l) = _
    rw [e]
    by_cases h : size w < 10
    · rw [show keep (w::l) = w::keep l by simp [keep,h]]
      rfl
    rw [show keep (w::l) = keep l by simp [keep,h],noYoung p h]
    rfl

/-- Every pending opening reconstructs exactly the younger stack and itself. -/
def Spelled (s : Stack) := ∀ a w b, s = a ++ w::b → readWord [] (true::w) = a ++ [w]

theorem spellPush {s} (h : Spelled s) : Spelled (push s) := by
  intro a w b e
  cases a with
  | nil =>
    have z : [] = w := (List.cons.inj e).1
    subst w
    rfl
  | cons y a =>
    obtain ⟨hy,tail⟩ := List.cons.inj e
    subst y
    change grow true s = a ++ w::b at tail
    obtain ⟨p,q,rfl,rfl,hq⟩ := List.map_eq_append_iff.mp tail
    obtain ⟨u,t,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp hq
    have k := h p u t rfl
    rw [← List.cons_append, appendWord, k]
    simp [readWord,next,push,grow]

theorem spellPop {s} (h : Spelled s) : Spelled (pop s) := by
  cases s with
  | nil =>
    intro a w b e
    cases a <;> contradiction
  | cons y s =>
    intro a w b e
    change grow false s = _ at e
    obtain ⟨p,q,rfl,rfl,hq⟩ := List.map_eq_append_iff.mp e
    obtain ⟨u,t,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp hq
    have k := h (y::p) u t rfl
    rw [← List.cons_append, appendWord, k]
    simp [readWord,next,pop,grow]
/-- Every reachable retained stack comes from a full stack satisfying Good and Spelled by keeping the recent frames. -/
theorem represent {s} (h : Reach s) :
    ∃ u, Good u ∧ Spelled u ∧ keep u = s := by
  induction h with
  | nil =>
    refine ⟨[],goodEmpty,?_,rfl⟩
    intro a w b e
    cases a <;> contradiction
  | up _ ih =>
    obtain ⟨u,g,k,rfl⟩ := ih
    exact ⟨_,goodPush g,spellPush k,projectOpen u⟩
  | down _ ih =>
    obtain ⟨u,g,k,rfl⟩ := ih
    exact ⟨_,goodPop g,spellPop k,projectClose g.1⟩

theorem decode {s} (h : Reach s) : readWord [] (suffix s) = s ∧ (suffix s).length ≤ 19 := by
  obtain ⟨u,g,k,rfl⟩ := represent h
  obtain ⟨t,ht⟩ := initial g.1
  unfold suffix
  cases e : (keep u).getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp e]
    exact ⟨rfl,Nat.zero_le _⟩
  | some w =>
    obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp e
    rw [hp] at ht ⊢
    rw [List.append_assoc] at ht
    have hw : w ∈ keep u := List.mem_of_getLast? e
    obtain ⟨m,a⟩ := List.mem_filter.mp hw
    have l := g.2 w m
    have lt : size w < 10 := of_decide_eq_true a
    refine ⟨k p w t ht,?_⟩
    change w.length + 1 ≤ 19
    omega

abbrev Short := {w : Word // w.length ≤ 19}

def encode (s : State) : Short := ⟨suffix s.val, (decode s.property).2⟩

theorem inject : Function.Injective encode := by
  intro x y h
  have e : suffix x.val = suffix y.val := congrArg Subtype.val h
  apply Subtype.ext
  rw [← (decode x.property).1, e, (decode y.property).1]

theorem finiteState : Finite State := by
  let _ : Finite Short := List.finite_length_le Bool 19
  exact Finite.of_injective _ inject

theorem numbering : ∃ n, Nonempty (Site ≃ Fin n) := by
  let _ : Finite State := finiteState
  let _ : Finite Site := Finite.of_injective enter (fun _ _ h ↦ Subtype.ext (congrArg (fun s : State ↦ s.val) h))
  exact Finite.exists_equiv_fin Site

end Sites
