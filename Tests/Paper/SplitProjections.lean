module

public import Tests.Paper.TreeLimit

@[expose] public section

/-! # The lower bound, the projections of a forest without its first tree

A set M of vertices of a forest F is a word of length |F|, and a vertex is in M if its letter is `true`. The word is in
preorder for the X-projection `projectX F M` and in postorder for the Y-projection `projectY F M`. The set may leave
out roots of F.

The X-projection is split as Π = (Π₁,Π₂). The trees of Π₁ are those whose roots are not roots of F. This file proves
that there is exactly one such splitting, and the formula for the projections of F = •(F')F'' in terms of those of F'
and F''.

For forests F₁ and F₂ let `graft F₁ F₂` be the forest that arises from F₁F₂ when the roots of F₂ become the children of
the last vertex of F₁ in preorder. It is F₂ if F₁ is empty. The reflected forest F* is `reflect F`. -/

open Growth1324.Forest.Trace (Bits)
open Growth1324.Lower TreeGaps RoundedParents
open Growth1324.Lower.TreeCoefficients (graft splitX)

namespace PaperLower
noncomputable section

/-! ## Definitions -/

/-- P = (Π₁,Π₂) is the split X-projection of (F,M). Take a vertex of M, so M = u ++ [true] ++ v. Its number in F, in
preorder and from 0, is |u|, and its number in the projection is the number of letters `true` in u. If it is a root of
the projection, then it lies in Π₁ if and only if it is not a root of F. The vertex with the number n is a root of a
forest if n is the number of vertices of some first trees, that is `Boundary`. -/
structure IsSplit (F : Forest) (M : Bits) (P : Forest × Forest) : Prop where
  /-- Π₁Π₂ is the X-projection. -/
  whole : P.1 ++ P.2 = projectX F M
  /-- The roots of Π₁ are the roots of the projection that are not roots of F. -/
  roots : ∀ u v, M = u ++ true :: v → Boundary (projectX F M) (u.count true) →
    (u.count true < size P.1 ↔ ¬ Boundary F u.length)

/-- The split X-projection of •(F')F'' from the X-projection A' of F' and the split X-projection (Π₁',Π₂') of F''. The
first case is that the first root is kept. -/
def joinX (x : Bool) (A : Forest) (P : Forest × Forest) : Forest × Forest :=
  if x then ([],graft [node A] P.1 ++ P.2) else (graft A P.1,P.2)

/-- The Y-projection of •(F')F'' from the Y-projections D' of F' and R' of F''. The first case is that the first root is
kept. -/
def joinY (y : Bool) (D R : Forest) : Forest :=
  if y then node D :: R else reflect (graft (reflect R) (reflect D))

/-! ## The splitting -/

theorem kept_exists : ∀ (M : Bits) (r : ℕ), r < M.count true →
    ∃ u v, M = u ++ true :: v ∧ u.count true = r
  | [], r, h => (Nat.not_lt_zero r h).elim
  | false :: M, r, h => by
    obtain ⟨u,v,rfl,e⟩ := kept_exists M r (by simpa using h)
    exact ⟨false :: u,v,rfl,by simpa using e⟩
  | true :: M, 0, _ => ⟨[],M,rfl,rfl⟩
  | true :: M, r + 1, h => by
    obtain ⟨u,v,rfl,e⟩ := kept_exists M r (by simpa using h)
    exact ⟨true :: u,v,rfl,by simp [e]⟩

theorem place {l c u v : Bits} (e : l ++ c = u ++ true :: v) :
    (∃ w, u = l ++ w ∧ c = w ++ true :: v) ∨ ∃ w, l = u ++ true :: w := by
  rcases List.append_eq_append_iff.mp e with ⟨w,h,h'⟩ | ⟨w,h,h'⟩
  · exact Or.inl ⟨w,h,h'⟩
  · cases w with
    | nil => exact Or.inl ⟨[],by simpa using h.symm,by simpa using h'.symm⟩
    | cons y w =>
      obtain ⟨rfl,_⟩ := List.cons.inj h'
      exact Or.inr ⟨w,h⟩

/-- The vertices of M in Π₁ are no roots of F, and the roots of Π₂ are roots of F. -/
theorem split_places (F : Forest) : ∀ M : Bits, M.length = size F → ∀ u v, M = u ++ true :: v →
    (u.count true < size (splitX F M).1 → ¬ Boundary F u.length) ∧
    ∀ s, u.count true = size (splitX F M).1 + s → Boundary (splitX F M).2 s → Boundary F u.length := by
  induction F with
  | nil =>
    intro M hM u v e
    rw [e,List.length_append,List.length_cons,show size [] = 0 from rfl] at hM
    omega
  | cons a H ih =>
    obtain ⟨J,rfl⟩ := children a
    intro M hM u v e
    rw [size_node] at hM
    obtain ⟨l,c,hl,hc,rfl⟩ := TreeCoefficients.Draw.bits_split hM
    cases l with
    | nil => simp at hl
    | cons x b =>
    have hb : b.length = size J := Nat.succ.inj hl
    have hA := size_X hb
    have hJ := half_node J
    rw [TreeCoefficients.split_cons x hb]
    generalize hP : splitX H c = P
    generalize projectX J b = A at hA
    have hT := half_node (graft A P.1)
    rw [TreeCoefficients.size_graft] at hT
    rcases place e with ⟨w,rfl,hw⟩ | ⟨w,hw⟩
    · obtain ⟨low,high⟩ := ih c hc w v hw
      rw [hP] at low high
      have len : (x :: b ++ w).length = half (node J) + w.length := by
        rw [List.length_append,hl,hJ]
      have pos : 0 < (x :: b ++ w).length := by rw [len,hJ]; omega
      have down (h : Boundary H w.length) : Boundary (node J :: H) (x :: b ++ w).length :=
        (boundary_cons _ _ pos).mpr ⟨w.length,len,h⟩
      cases x with
      | true =>
        change ((true :: b ++ w).count true < size [] → _) ∧
          ∀ s, (true :: b ++ w).count true = size [] + s →
            Boundary (graft [node A] P.1 ++ P.2) s → _
        have num : (true :: b ++ w).count true = b.count true + 1 + w.count true := by
          simp
          omega
        rw [num,TreeCoefficients.graft_node,show size [] = 0 from rfl]
        refine ⟨fun h ↦ (Nat.not_lt_zero _ h).elim,fun s hs hB ↦ down ?_⟩
        obtain ⟨k,hk,hB⟩ := (boundary_cons _ _ (by omega)).mp hB
        exact high k (by omega) hB
      | false =>
        change ((false :: b ++ w).count true < size (graft A P.1) → _) ∧
          ∀ s, (false :: b ++ w).count true = size (graft A P.1) + s → Boundary P.2 s → _
        have num : (false :: b ++ w).count true = b.count true + w.count true := by simp
        rw [num,TreeCoefficients.size_graft]
        refine ⟨fun h hB ↦ ?_,fun s hs hB ↦ down (high s (by omega) hB)⟩
        obtain ⟨k,hk,hB⟩ := (boundary_cons _ _ pos).mp hB
        rw [len] at hk
        obtain rfl := Nat.add_left_cancel hk
        exact low (by omega) hB
    · cases u with
      | nil =>
        obtain ⟨rfl,_⟩ := List.cons.inj hw
        exact ⟨fun h ↦ (Nat.not_lt_zero _ h).elim,fun _ _ _ ↦ boundary_zero _⟩
      | cons z u =>
        obtain ⟨rfl,_⟩ := List.cons.inj hw
        have hw : b = u ++ true :: w := (List.cons.inj hw).2
        have cnt : b.count true = u.count true + 1 + w.count true := by
          rw [hw,List.count_append,List.count_cons_self]
          omega
        have len : b.length = u.length + 1 + w.length := by
          rw [hw,List.length_append,List.length_cons]
          omega
        cases x with
        | true =>
          change ((true :: u).count true < size [] → _) ∧
            ∀ s, (true :: u).count true = size [] + s → Boundary (graft [node A] P.1 ++ P.2) s → _
          rw [List.count_cons_self,TreeCoefficients.graft_node,show size [] = 0 from rfl]
          refine ⟨fun h ↦ (Nat.not_lt_zero _ h).elim,fun s hs hB ↦ ?_⟩
          obtain ⟨k,hk,_⟩ := (boundary_cons _ _ (by omega)).mp hB
          omega
        | false =>
          change ((false :: u).count true < size (graft A P.1) → _) ∧
            ∀ s, (false :: u).count true = size (graft A P.1) + s → Boundary P.2 s → _
          have num : (false :: u).count true = u.count true := by simp
          rw [num,TreeCoefficients.size_graft]
          refine ⟨fun _ hB ↦ ?_,fun s hs _ ↦ by omega⟩
          obtain ⟨k,hk,_⟩ := (boundary_cons (n := (false :: u).length) _ _ (Nat.succ_pos _)).mp hB
          rw [List.length_cons] at hk
          omega

/-- The splitting of the library has the printed property. -/
theorem split_library {F : Forest} {M : Bits} (hM : M.length = size F) : IsSplit F M (splitX F M) := by
  have whole := TreeCoefficients.split_project hM
  refine ⟨whole.symm,fun u v e root ↦ ?_⟩
  obtain ⟨low,high⟩ := split_places F M hM u v e
  refine ⟨low,fun no ↦ ?_⟩
  by_contra big
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt big)
  rw [whole,hs,boundary_tail] at root
  exact no (high s hs root)

theorem split_le {F : Forest} {M : Bits} {P Q : Forest × Forest} (hM : M.length = size F)
    (h : IsSplit F M P) (h' : IsSplit F M Q) : Q.1.length ≤ P.1.length := by
  by_contra! lt
  rcases List.append_eq_append_iff.mp (h.whole.trans h'.whole.symm) with ⟨w,e,_⟩ | ⟨w,e,_⟩
  · cases w with
    | nil =>
      rw [e,List.append_nil] at lt
      exact lt.false
    | cons a w =>
      obtain ⟨A,rfl⟩ := children a
      have big : size P.1 < size Q.1 := by
        rw [e,size_append,size_node]
        omega
      have all : size P.1 < M.count true := by
        rw [← size_X hM,← h'.whole,size_append]
        omega
      obtain ⟨u,v,eM,num⟩ := kept_exists M _ all
      have root : Boundary (projectX F M) (u.count true) := num ▸ ⟨P.1,P.2,h.whole.symm,rfl⟩
      have no := (h'.roots u v eM root).mp (num ▸ big)
      exact (num ▸ (h.roots u v eM root).mpr no : size P.1 < size P.1).false
  · rw [e,List.length_append] at lt
    omega

theorem split_unique {F : Forest} {M : Bits} {P Q : Forest × Forest} (hM : M.length = size F)
    (h : IsSplit F M P) (h' : IsSplit F M Q) : P = Q := by
  obtain ⟨a,b⟩ := List.append_inj (h.whole.trans h'.whole.symm)
    (le_antisymm (split_le hM h' h) (split_le hM h h'))
  exact Prod.ext a b

theorem split_iff {F : Forest} {M : Bits} {P : Forest × Forest} (hM : M.length = size F) :
    IsSplit F M P ↔ splitX F M = P :=
  ⟨split_unique hM (split_library hM),fun h ↦ h ▸ split_library hM⟩

/-- Every set of vertices has exactly one split X-projection. -/
theorem split_exists_unique {F : Forest} {M : Bits} (hM : M.length = size F) : ∃! P, IsSplit F M P :=
  ⟨splitX F M,split_library hM,fun _ h ↦ split_unique hM h (split_library hM)⟩

/-- The formula for the projections. Let F = •(F')F''.
(i) Let M consist of the first root, if ε = 1, and of the sets b in F' and c in F''. Let A' be the X-projection of
(F',b), and let Π' = (Π₁',Π₂') be the split X-projection of (F'',c). Then the split X-projection of (F,M) is
(∅,(•(A')◁Π₁')Π₂') if ε = 1, and (A'◁Π₁',Π₂') if ε = 0.
(ii) Let M' consist of the first root, if ε' = 1, and of the sets b' in F' and c' in F''. Let D' and R' be the
Y-projections of (F',b') and (F'',c'). Then the Y-projection of (F,M') is •(D')R' if ε' = 1, and (R'*◁D'*)* if ε' = 0.
In preorder the first root comes before the vertices of F', and in postorder it comes after them. -/
theorem formula_rules (F F'' : Forest) :
    (∀ (x : Bool) (b c : Bits) (P : Forest × Forest), b.length = size F → c.length = size F'' →
      IsSplit F'' c P →
      IsSplit (node F :: F'') ([x] ++ b ++ c)
        (if x then ([],graft [node (projectX F b)] P.1 ++ P.2) else (graft (projectX F b) P.1,P.2))) ∧
    ∀ (y : Bool) (b c : Bits), b.length = size F → c.length = size F'' →
      projectY (node F :: F'') (b ++ [y] ++ c) =
        if y then node (projectY F b) :: projectY F'' c
        else reflect (graft (reflect (projectY F'' c)) (reflect (projectY F b))) := by
  constructor
  · intro x b c P hb hc h
    have len : ([x] ++ b ++ c).length = size (node F :: F'') := by
      rw [List.length_append,List.length_append,hb,hc,size_node,List.length_singleton]
      omega
    rw [split_iff len]
    refine (TreeCoefficients.split_cons x hb F'' c).trans ?_
    rw [(split_iff hc).mp h]
    rfl
  · intro y b c hb hc
    exact TreeCoefficients.projectY_cons y hb hc

end
end PaperLower

/-- info: 'PaperLower.split_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.split_exists_unique

/-- info: 'PaperLower.formula_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.formula_rules
