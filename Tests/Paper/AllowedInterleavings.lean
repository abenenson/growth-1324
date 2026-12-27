import Tests.Paper.JoiningCell
import Tests.Paper.Vectors

/-! # Sections 2.3, 4.2 and 5.2, the numbers of allowed interleavings

The definitions follow the words of the page: the vertices of a plane forest, proper descendants, preorder and
postorder, interleavings of two sequences and the forbidden crossing. `B₂_interleavings` says that B(T,U), as it is used
in Sections 4 and 5, is the number of all interleavings of T, read in preorder, with U, read in postorder, that contain
no forbidden crossing. The last two theorems do the same for B°(D,H) and for the interleavings in W. -/

namespace PaperLower.Interleavings
open Domino Domino.Motif Domino.Checker.Direct.Cuts

/-! ### The words of the page -/

/-- The vertices of a plane forest. A nonempty forest is a tree with a root and the child forest H, followed by the
other trees G. Its vertices are the root, the vertices of H and the vertices of G. -/
inductive Vertex : Forest → Type
  | root {H G : Forest} : Vertex (.node H G)
  | inner {H G : Forest} (v : Vertex H) : Vertex (.node H G)
  | next {H G : Forest} (v : Vertex G) : Vertex (.node H G)

/-- `Descendant x y` means that x is a proper descendant of y. The proper descendants of the root of a tree are all
vertices of its child forest. -/
inductive Descendant : {F : Forest} → Vertex F → Vertex F → Prop
  | root {H G : Forest} (x : Vertex H) : Descendant (Vertex.inner (G := G) x) Vertex.root
  | inner {H G : Forest} {x y : Vertex H} (h : Descendant x y) :
      Descendant (Vertex.inner (G := G) x) (Vertex.inner y)
  | next {H G : Forest} {x y : Vertex G} (h : Descendant x y) :
      Descendant (Vertex.next (H := H) x) (Vertex.next y)

/-- Preorder: the first root, then H, then G. -/
def preorder : (F : Forest) → List (Vertex F)
  | .nil => []
  | .node H G => Vertex.root :: ((preorder H).map (Vertex.inner (G := G)) ++ (preorder G).map (Vertex.next (H := H)))

/-- Postorder: H, then the first root, then G. -/
def postorder : (F : Forest) → List (Vertex F)
  | .nil => []
  | .node H G => (postorder H).map (Vertex.inner (G := G)) ++ Vertex.root :: (postorder G).map (Vertex.next (H := H))

section
variable {α β : Type}

/-- The entries of the first sequence in a joint sequence, in their order. -/
def lefts (w : List (α ⊕ β)) : List α := w.filterMap Sum.getLeft?

/-- The entries of the second sequence in a joint sequence, in their order. -/
def rights (w : List (α ⊕ β)) : List β := w.filterMap Sum.getRight?

/-- An interleaving of two sequences consists of all entries of both and keeps the order of each. -/
def Interleaves (w : List (α ⊕ β)) (a : List α) (b : List β) : Prop := lefts w = a ∧ rights w = b

end

/-- The forbidden crossing of Lemma 3. From left to right w contains v, u, v', u' with v, v' in U and u, u' in T, such
that v is a proper descendant of v' and u' is a proper descendant of u. -/
def Crossing {T U : Forest} (w : List (Vertex T ⊕ Vertex U)) : Prop :=
  ∃ (i j k l : ℕ) (v v' : Vertex U) (u u' : Vertex T), i < j ∧ j < k ∧ k < l ∧
    w[i]? = some (.inr v) ∧ w[j]? = some (.inl u) ∧ w[k]? = some (.inr v') ∧ w[l]? = some (.inl u') ∧
    Descendant v v' ∧ Descendant u' u

/-- The allowed interleavings of T, read in preorder, with U, read in postorder. -/
abbrev Allowed (T U : Forest) :=
  {w : List (Vertex T ⊕ Vertex U) // Interleaves w (preorder T) (postorder U) ∧ ¬ Crossing w}

/-! ### The places of a vertex in the two orders -/

private def prePos : (F : Forest) → Vertex F → ℕ
  | .node _ _, .root => 0
  | .node H _, .inner v => prePos H v + 1
  | .node H G, .next v => nodes H + 1 + prePos G v

private def postPos : (F : Forest) → Vertex F → ℕ
  | .node H _, .root => nodes H
  | .node H _, .inner v => postPos H v
  | .node H G, .next v => nodes H + 1 + postPos G v

private theorem pre_range (F : Forest) : (preorder F).map (prePos F) = List.range (nodes F) := by
  induction F with
  | nil => rfl
  | node H G hH hG =>
    have a : ((preorder H).map (Vertex.inner (G := G))).map (prePos (.node H G)) =
        (List.range (nodes H)).map (· + 1) := by
      rw [← hH,List.map_map,List.map_map]
      rfl
    have b : ((preorder G).map (Vertex.next (H := H))).map (prePos (.node H G)) =
        (List.range (nodes G)).map (nodes H + 1 + ·) := by
      rw [← hG,List.map_map,List.map_map]
      rfl
    rw [preorder,List.map_cons,List.map_append,a,b,nodes,List.range_succ_eq_map,List.range_add,List.map_append,
      List.map_map]
    refine congrArg₂ List.cons rfl (congrArg₂ (· ++ ·) rfl (List.map_congr_left fun x _ ↦ ?_))
    change nodes H + 1 + x = nodes H + x + 1
    omega

private theorem post_range (F : Forest) : (postorder F).map (postPos F) = List.range (nodes F) := by
  induction F with
  | nil => rfl
  | node H G hH hG =>
    have a : ((postorder H).map (Vertex.inner (G := G))).map (postPos (.node H G)) = List.range (nodes H) := by
      rw [← hH,List.map_map]
      rfl
    have b : ((postorder G).map (Vertex.next (H := H))).map (postPos (.node H G)) =
        (List.range (nodes G)).map (nodes H + 1 + ·) := by
      rw [← hG,List.map_map,List.map_map]
      rfl
    rw [postorder,List.map_append,List.map_cons,a,b,nodes,Nat.add_assoc,List.range_add,List.range_succ_eq_map,
      List.map_cons,List.map_map]
    refine congrArg (List.range (nodes H) ++ ·) (congrArg₂ List.cons rfl (List.map_congr_left fun x _ ↦ ?_))
    change nodes H + 1 + x = nodes H + (x + 1)
    omega

section
variable {γ : Type} {l : List γ} {f : γ → ℕ} {n i : ℕ}

private theorem place_length (h : l.map f = List.range n) : l.length = n := by
  have e := congrArg List.length h
  rwa [List.length_map,List.length_range] at e

private theorem place_exists (h : l.map f = List.range n) (hi : i < n) : ∃ v, l[i]? = some v ∧ f v = i := by
  have e : (l.map f)[i]? = some i := by
    rw [h]
    exact List.getElem?_range hi
  rw [List.getElem?_map] at e
  exact Option.map_eq_some_iff.mp e

private theorem place_eq (h : l.map f = List.range n) {v : γ} (hv : l[i]? = some v) : i = f v := by
  have e : (l.map f)[i]? = some (f v) := by
    rw [List.getElem?_map]
    exact congrArg (Option.map f) hv
  rw [h] at e
  obtain ⟨_,t⟩ := List.getElem?_eq_some_iff.mp e
  rwa [List.getElem_range] at t

end

/-- `rank F` takes the place in postorder to the place in preorder. -/
private theorem position (F : Forest) (v : Vertex F) :
    postPos F v < nodes F ∧ rank F (postPos F v) = prePos F v := by
  induction F with
  | nil => cases v
  | node H G hH hG =>
    cases v with
    | root =>
      refine ⟨?_,first_rank H G⟩
      rw [nodes]
      change nodes H < _
      omega
    | inner v =>
      obtain ⟨h,e⟩ := hH v
      refine ⟨?_,?_⟩
      · rw [nodes]
        change postPos H v < _
        omega
      · change rank (.node H G) (postPos H v) = prePos H v + 1
        rw [child_rank h,e]
    | next v =>
      obtain ⟨h,e⟩ := hG v
      refine ⟨?_,?_⟩
      · rw [nodes]
        change nodes H + 1 + postPos G v < _
        omega
      · change rank (.node H G) (nodes H + 1 + postPos G v) = nodes H + 1 + prePos G v
        rw [next_rank,e]

private theorem places_of {F : Forest} {x y : Vertex F} (h : Descendant x y) :
    postPos F x < postPos F y ∧ prePos F y < prePos F x := by
  induction h with
  | root x => exact ⟨(position _ x).1,Nat.succ_pos _⟩
  | inner _ ih => exact ⟨ih.1,Nat.succ_lt_succ ih.2⟩
  | @next H _ _ _ _ ih => exact ⟨Nat.add_lt_add_left ih.1 (nodes H + 1),Nat.add_lt_add_left ih.2 (nodes H + 1)⟩

/-- A vertex that comes later in preorder and earlier in postorder is a proper descendant. -/
private theorem descendant_of {F : Forest} (x y : Vertex F) (a : postPos F x < postPos F y)
    (b : prePos F y < prePos F x) : Descendant x y := by
  induction F with
  | nil => cases x
  | node H G hH hG =>
    cases x with
    | root =>
      cases y with
      | root => exact absurd a (lt_irrefl _)
      | inner y => exact absurd (position H y).1 (lt_asymm a)
      | next y => exact absurd b (Nat.not_lt_zero _)
    | inner x =>
      cases y with
      | root => exact .root x
      | inner y => exact .inner (hH x y a (Nat.lt_of_succ_lt_succ b))
      | next y =>
        exfalso
        have h := rank_lt (position H x).1
        rw [(position H x).2] at h
        change nodes H + 1 + prePos G y < prePos H x + 1 at b
        omega
    | next x =>
      cases y with
      | root =>
        exfalso
        change nodes H + 1 + postPos G x < nodes H at a
        omega
      | inner y =>
        exfalso
        have h := (position H y).1
        change nodes H + 1 + postPos G x < postPos H y at a
        omega
      | next y =>
        change nodes H + 1 + postPos G x < nodes H + 1 + postPos G y at a
        change nodes H + 1 + prePos G y < nodes H + 1 + prePos G x at b
        exact .next (hG x y (Nat.lt_of_add_lt_add_left a) (Nat.lt_of_add_lt_add_left b))

/-! ### An interleaving and its gaps -/

section
variable {α β : Type}

/-- The number of entries of the first sequence among the first k entries of w. -/
private def before : List (α ⊕ β) → ℕ → ℕ
  | [], _ => 0
  | .inl _ :: _, 0 => 0
  | .inr _ :: _, 0 => 0
  | .inl _ :: w, k+1 => before w k + 1
  | .inr _ :: w, k+1 => before w k

/-- The number of entries of the first sequence before the entry number i of the second sequence. -/
private def gapOf : List (α ⊕ β) → ℕ → ℕ
  | [], _ => 0
  | .inl _ :: w, i => gapOf w i + 1
  | .inr _ :: _, 0 => 0
  | .inr _ :: w, i+1 => gapOf w i

private theorem left_at (w : List (α ⊕ β)) {k : ℕ} {x : α} (h : w[k]? = some (.inl x)) :
    (lefts w)[before w k]? = some x := by
  induction w generalizing k with
  | nil => simp at h
  | cons e w ih =>
    cases k with
    | zero =>
      obtain rfl : e = .inl x := by simpa using h
      rfl
    | succ k =>
      rw [List.getElem?_cons_succ] at h
      cases e with
      | inl y =>
        change (y :: lefts w)[before w k + 1]? = some x
        rw [List.getElem?_cons_succ]
        exact ih h
      | inr y => exact ih h

private theorem left_exists (w : List (α ⊕ β)) {p : ℕ} {x : α} (h : (lefts w)[p]? = some x) :
    ∃ k, w[k]? = some (.inl x) ∧ before w k = p := by
  induction w generalizing p with
  | nil => simp [lefts] at h
  | cons e w ih =>
    cases e with
    | inl y =>
      change (y :: lefts w)[p]? = some x at h
      cases p with
      | zero =>
        obtain rfl : y = x := by simpa using h
        exact ⟨0,rfl,rfl⟩
      | succ p =>
        rw [List.getElem?_cons_succ] at h
        obtain ⟨k,a,b⟩ := ih h
        exact ⟨k+1,by rw [List.getElem?_cons_succ]; exact a,congrArg (· + 1) b⟩
    | inr y =>
      change (lefts w)[p]? = some x at h
      obtain ⟨k,a,b⟩ := ih h
      exact ⟨k+1,by rw [List.getElem?_cons_succ]; exact a,b⟩

private theorem right_at (w : List (α ⊕ β)) {k : ℕ} {y : β} (h : w[k]? = some (.inr y)) :
    ∃ i, (rights w)[i]? = some y ∧ gapOf w i = before w k := by
  induction w generalizing k with
  | nil => simp at h
  | cons e w ih =>
    cases k with
    | zero =>
      obtain rfl : e = .inr y := by simpa using h
      exact ⟨0,rfl,rfl⟩
    | succ k =>
      rw [List.getElem?_cons_succ] at h
      obtain ⟨i,a,b⟩ := ih h
      cases e with
      | inl z => exact ⟨i,a,congrArg (· + 1) b⟩
      | inr z =>
        refine ⟨i+1,?_,b⟩
        change (z :: rights w)[i+1]? = some y
        rw [List.getElem?_cons_succ]
        exact a

private theorem right_exists (w : List (α ⊕ β)) {i : ℕ} {y : β} (h : (rights w)[i]? = some y) :
    ∃ k, w[k]? = some (.inr y) ∧ before w k = gapOf w i := by
  induction w generalizing i with
  | nil => simp [rights] at h
  | cons e w ih =>
    cases e with
    | inl z =>
      change (rights w)[i]? = some y at h
      obtain ⟨k,a,b⟩ := ih h
      exact ⟨k+1,by rw [List.getElem?_cons_succ]; exact a,congrArg (· + 1) b⟩
    | inr z =>
      change (z :: rights w)[i]? = some y at h
      cases i with
      | zero =>
        obtain rfl : z = y := by simpa using h
        exact ⟨0,rfl,rfl⟩
      | succ i =>
        rw [List.getElem?_cons_succ] at h
        obtain ⟨k,a,b⟩ := ih h
        exact ⟨k+1,by rw [List.getElem?_cons_succ]; exact a,b⟩

private theorem before_mono (w : List (α ⊕ β)) {k l : ℕ} (h : k ≤ l) : before w k ≤ before w l := by
  induction w generalizing k l with
  | nil => exact le_rfl
  | cons e w ih =>
    cases k with
    | zero => cases e <;> exact Nat.zero_le _
    | succ k =>
      cases l with
      | zero => exact absurd h (Nat.not_succ_le_zero k)
      | succ l =>
        have t := ih (Nat.le_of_succ_le_succ h)
        cases e with
        | inl _ => exact Nat.succ_le_succ t
        | inr _ => exact t

private theorem before_lt (w : List (α ⊕ β)) {k l : ℕ} {x : α} (h : w[k]? = some (.inl x)) (kl : k < l) :
    before w k < before w l := by
  induction w generalizing k l with
  | nil => simp at h
  | cons e w ih =>
    cases l with
    | zero => exact absurd kl (Nat.not_lt_zero k)
    | succ l =>
      cases k with
      | zero =>
        obtain rfl : e = .inl x := by simpa using h
        exact Nat.succ_pos _
      | succ k =>
        rw [List.getElem?_cons_succ] at h
        have t := ih h (Nat.lt_of_succ_lt_succ kl)
        cases e with
        | inl _ => exact Nat.succ_lt_succ t
        | inr _ => exact t

private theorem lt_of_before (w : List (α ⊕ β)) {k l : ℕ} (h : before w k < before w l) : k < l :=
  lt_of_not_ge fun e ↦ h.not_ge (before_mono w e)

private theorem lt_of_le_before (w : List (α ⊕ β)) {k l : ℕ} {x : α} {y : β} (hk : w[k]? = some (.inr y))
    (hl : w[l]? = some (.inl x)) (h : before w k ≤ before w l) : k < l := by
  rcases lt_trichotomy k l with a | a | a
  · exact a
  · rw [a,hl] at hk
    cases hk
  · exact absurd (before_lt w hl a) h.not_gt

private theorem gap_bound (w : List (α ⊕ β)) {i : ℕ} (h : i < (rights w).length) :
    gapOf w i ≤ (lefts w).length := by
  induction w generalizing i with
  | nil => exact Nat.zero_le _
  | cons e w ih =>
    cases e with
    | inl _ => exact Nat.succ_le_succ (ih h)
    | inr _ =>
      cases i with
      | zero => exact Nat.zero_le _
      | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

private theorem gap_mono (w : List (α ⊕ β)) {i j : ℕ} (ij : i ≤ j) (h : j < (rights w).length) :
    gapOf w i ≤ gapOf w j := by
  induction w generalizing i j with
  | nil => exact le_rfl
  | cons e w ih =>
    cases e with
    | inl _ => exact Nat.succ_le_succ (ih ij h)
    | inr _ =>
      cases i with
      | zero => exact Nat.zero_le _
      | succ i =>
        cases j with
        | zero => exact absurd ij (Nat.not_succ_le_zero i)
        | succ j => exact ih (Nat.le_of_succ_le_succ ij) (Nat.lt_of_succ_lt_succ h)

/-- The two sequences and the gaps determine the interleaving. -/
private theorem word_ext (w w' : List (α ⊕ β)) (a : lefts w = lefts w') (b : rights w = rights w')
    (g : ∀ i < (rights w).length, gapOf w i = gapOf w' i) : w = w' := by
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil => rfl
    | cons e w' =>
      cases e with
      | inl x =>
        have a' : ([] : List α) = x :: lefts w' := a
        cases a'
      | inr y =>
        have b' : ([] : List β) = y :: rights w' := b
        cases b'
  | cons e w ih =>
    cases w' with
    | nil =>
      cases e with
      | inl x =>
        have a' : x :: lefts w = [] := a
        cases a'
      | inr y =>
        have b' : y :: rights w = [] := b
        cases b'
    | cons e' w' =>
      cases e with
      | inl x =>
        cases e' with
        | inl x' =>
          have a' : x :: lefts w = x' :: lefts w' := a
          obtain ⟨p,q⟩ := List.cons.inj a'
          rw [p]
          exact congrArg (List.cons (Sum.inl x')) (ih w' q b fun i hi ↦ Nat.succ.inj (g i hi))
        | inr y =>
          have b' : rights w = y :: rights w' := b
          have h : 0 < (rights w).length := by
            rw [b']
            exact Nat.succ_pos _
          exact absurd (g 0 h) (Nat.succ_ne_zero _)
      | inr y =>
        cases e' with
        | inl x => exact absurd (g 0 (Nat.succ_pos _)).symm (Nat.succ_ne_zero _)
        | inr y' =>
          have b' : y :: rights w = y' :: rights w' := b
          obtain ⟨p,q⟩ := List.cons.inj b'
          rw [p]
          exact congrArg (List.cons (Sum.inr y')) (ih w' a q fun i hi ↦ g (i+1) (Nat.succ_lt_succ hi))

private theorem lefts_map : ∀ a : List α, lefts (a.map Sum.inl : List (α ⊕ β)) = a
  | [] => rfl
  | x :: a => congrArg (List.cons x) (lefts_map a)

private theorem rights_map : ∀ a : List α, rights (a.map Sum.inl : List (α ⊕ β)) = []
  | [] => rfl
  | _ :: a => rights_map a

/-- Every nondecreasing sequence of gaps belongs to an interleaving. -/
private theorem exists_word (b : List β) : ∀ (a : List α) (g : ℕ → ℕ), (∀ i < b.length, g i ≤ a.length) →
    (∀ i j, i ≤ j → j < b.length → g i ≤ g j) →
    ∃ w : List (α ⊕ β), lefts w = a ∧ rights w = b ∧ ∀ i < b.length, gapOf w i = g i := by
  induction b with
  | nil =>
    intro a g _ _
    exact ⟨a.map Sum.inl,lefts_map a,rights_map a,fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | cons y b ih =>
    have start (a : List α) (g : ℕ → ℕ) (bound : ∀ i < (y :: b).length, g i ≤ a.length)
        (mono : ∀ i j, i ≤ j → j < (y :: b).length → g i ≤ g j) (zero : g 0 = 0) :
        ∃ w : List (α ⊕ β), lefts w = a ∧ rights w = y :: b ∧ ∀ i < (y :: b).length, gapOf w i = g i := by
      obtain ⟨w,p,q,r⟩ := ih a (fun i ↦ g (i+1)) (fun i hi ↦ bound (i+1) (Nat.succ_lt_succ hi))
        (fun i j ij hj ↦ mono (i+1) (j+1) (Nat.succ_le_succ ij) (Nat.succ_lt_succ hj))
      refine ⟨Sum.inr y :: w,p,congrArg (List.cons y) q,fun i hi ↦ ?_⟩
      cases i with
      | zero => exact zero.symm
      | succ i => exact r i (Nat.lt_of_succ_lt_succ hi)
    intro a
    induction a with
    | nil =>
      intro g bound mono
      exact start [] g bound mono (Nat.le_zero.mp (bound 0 (Nat.succ_pos _)))
    | cons x a iha =>
      intro g bound mono
      by_cases zero : g 0 = 0
      · exact start (x :: a) g bound mono zero
      · obtain ⟨w,p,q,r⟩ := iha (fun i ↦ g i - 1) (fun i hi ↦ Nat.sub_le_of_le_add (bound i hi))
          (fun i j ij hj ↦ Nat.sub_le_sub_right (mono i j ij hj) 1)
        refine ⟨Sum.inl x :: w,congrArg (List.cons x) p,q,fun i hi ↦ ?_⟩
        have pos : 1 ≤ g i := (Nat.one_le_iff_ne_zero.mpr zero).trans (mono 0 i (Nat.zero_le i) hi)
        exact (congrArg (· + 1) (r i hi)).trans (Nat.sub_add_cancel pos)

end

/-! ### The crossing and the condition of the library -/

variable {T U : Forest}

private theorem legal_of {w : List (Vertex T ⊕ Vertex U)} (h : Interleaves w (preorder T) (postorder U))
    (no : ¬ Crossing w) : Eight.Legal T U (gapOf w) := by
  obtain ⟨hT,hU⟩ := h
  have size : (rights w).length = nodes U := by rw [hU,place_length (post_range U)]
  refine ⟨fun i hi ↦ ?_,fun i j ij hj ↦ gap_mono w ij (hj.trans_eq size.symm),fun i j ij hj e ↦ ?_⟩
  · have t := gap_bound w (hi.trans_eq size.symm)
    rwa [hT,place_length (pre_range T)] at t
  refine Context.barrier_le.mpr fun x y xy hy lo hi ↦ ?_
  by_contra bad
  obtain ⟨v,hv,ev⟩ := place_exists (post_range U) (ij.trans hj)
  obtain ⟨v',hv',ev'⟩ := place_exists (post_range U) hj
  obtain ⟨u,hu,eu⟩ := place_exists (pre_range T) (rank_lt hy)
  obtain ⟨u',hu',eu'⟩ := place_exists (pre_range T) (rank_lt (xy.trans hy))
  rw [← hU] at hv hv'
  rw [← hT] at hu hu'
  obtain ⟨k₁,w₁,b₁⟩ := right_exists w hv
  obtain ⟨k₂,w₂,b₂⟩ := left_exists w hu
  obtain ⟨k₃,w₃,b₃⟩ := right_exists w hv'
  obtain ⟨k₄,w₄,b₄⟩ := left_exists w hu'
  have pu : postPos T u = y := rank_inj (position T u).1 hy ((position T u).2.trans eu)
  have pu' : postPos T u' = x := rank_inj (position T u').1 (xy.trans hy) ((position T u').2.trans eu')
  refine no ⟨k₁,k₂,k₃,k₄,v,v',u,u',lt_of_le_before w w₁ w₂ ?_,lt_of_before w ?_,lt_of_le_before w w₃ w₄ ?_,
    w₁,w₂,w₃,w₄,descendant_of v v' ?_ ?_,descendant_of u' u ?_ ?_⟩
  · rw [b₁,b₂]
    exact not_lt.mp bad
  · rw [b₂,b₃]
    exact lo
  · rw [b₃,b₄]
    exact hi
  · rw [ev,ev']
    exact ij
  · rw [← (position U v).2,← (position U v').2,ev,ev']
    exact e
  · rw [pu,pu']
    exact xy
  · rw [eu,eu']
    exact lo.trans_le hi

private theorem no_crossing (x : Context.Layout T U) {w : List (Vertex T ⊕ Vertex U)}
    (h : Interleaves w (preorder T) (postorder U)) (g : ∀ i < nodes U, gapOf w i = Eight.gap x i) :
    ¬ Crossing w := by
  obtain ⟨hT,hU⟩ := h
  rintro ⟨i,j,k,l,v,v',u,u',ij,jk,kl,hi,hj,hk,hl,dv,du⟩
  obtain ⟨p,hp,gp⟩ := right_at w hi
  obtain ⟨q,hq,gq⟩ := right_at w hk
  have a := left_at w hj
  have b := left_at w hl
  rw [hU] at hp hq
  rw [hT] at a b
  have ep := place_eq (post_range U) hp
  have eq := place_eq (post_range U) hq
  have ea := place_eq (pre_range T) a
  have eb := place_eq (pre_range T) b
  have pU : p < nodes U := ep.trans_lt (position U v).1
  have qU : q < nodes U := eq.trans_lt (position U v').1
  have pq : p < q := by
    rw [ep,eq]
    exact (places_of dv).1
  have inv : rank U q < rank U p := by
    rw [ep,eq,(position U v).2,(position U v').2]
    exact (places_of dv).2
  have valid := Context.barrier_le.mp (Eight.gap_valid x pq qU inv) (postPos T u') (postPos T u) (places_of du).1
    (position T u).1
  rw [(position T u).2,(position T u').2,← ea,← eb,← g p pU,← g q qU,gp,gq] at valid
  exact (valid (before_lt w hj jk) (before_mono w kl.le)).not_ge (before_mono w ij.le)

private noncomputable def toLayout (w : Allowed T U) : Context.Layout T U :=
  Eight.layout (gapOf w.val) (legal_of w.property.1 w.property.2)

private theorem toLayout_gap (w : Allowed T U) {i : ℕ} (hi : i < nodes U) :
    Eight.gap (toLayout w) i = gapOf w.val i := Eight.gap_layout (legal_of w.property.1 w.property.2) hi

private theorem toLayout_bijective : Function.Bijective (toLayout (T := T) (U := U)) := by
  have size {w : List (Vertex T ⊕ Vertex U)} (h : rights w = postorder U) : (rights w).length = nodes U := by
    rw [h,place_length (post_range U)]
  constructor
  · intro a b e
    refine Subtype.ext (word_ext a.val b.val (a.property.1.1.trans b.property.1.1.symm)
      (a.property.1.2.trans b.property.1.2.symm) fun i hi ↦ ?_)
    have hi' : i < nodes U := hi.trans_eq (size a.property.1.2)
    rw [← toLayout_gap a hi',← toLayout_gap b hi',e]
  · intro x
    have n : (postorder U).length = nodes U := place_length (post_range U)
    obtain ⟨w,hT,hU,g⟩ := exists_word (postorder U) (preorder T) (Eight.gap x)
      (fun i hi ↦ (Eight.gap_le x (hi.trans_eq n)).trans_eq (place_length (pre_range T)).symm)
      (fun i j ij hj ↦ Eight.gap_mono x ij (hj.trans_eq n))
    have g' (i : ℕ) (hi : i < nodes U) : gapOf w i = Eight.gap x i := g i (hi.trans_eq n.symm)
    refine ⟨⟨w,⟨hT,hU⟩,no_crossing x ⟨hT,hU⟩ g'⟩,Eight.layout_ext fun i hi ↦ ?_⟩
    exact (toLayout_gap _ hi).trans (g' i hi)

/-! ### The first and the last entry -/

private theorem place_lt {γ : Type} {l : List γ} {i : ℕ} {x : γ} (h : l[i]? = some x) : i < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

private theorem first_iff {α β : Type} (w : List (α ⊕ β)) :
    (∃ v, w.head? = some (.inr v)) ↔ ∃ i < (rights w).length, gapOf w i = 0 := by
  cases w with
  | nil => exact ⟨fun ⟨_,h⟩ ↦ absurd h (by simp),fun ⟨i,h,_⟩ ↦ absurd h (Nat.not_lt_zero i)⟩
  | cons e w =>
    cases e with
    | inl x => exact ⟨fun ⟨_,h⟩ ↦ absurd h (by simp),fun ⟨_,_,h⟩ ↦ absurd h (Nat.succ_ne_zero _)⟩
    | inr y => exact ⟨fun _ ↦ ⟨0,Nat.succ_pos _,rfl⟩,fun _ ↦ ⟨y,rfl⟩⟩

private theorem last_iff {α β : Type} (w : List (α ⊕ β)) :
    (w = [] ∨ ∃ u, w.getLast? = some (.inl u)) ↔ ∀ i < (rights w).length, gapOf w i < (lefts w).length := by
  rw [List.getLast?_eq_getElem?]
  constructor
  · rintro (rfl | ⟨u,hu⟩) i hi
    · exact absurd hi (Nat.not_lt_zero i)
    · obtain ⟨k,hk,e⟩ := right_exists w (List.getElem?_eq_getElem hi)
      rw [← e]
      exact (before_mono w (Nat.le_sub_one_of_lt (place_lt hk))).trans_lt (place_lt (left_at w hu))
  · intro h
    by_cases n : w = []
    · exact .inl n
    have last : w.length - 1 < w.length := Nat.sub_one_lt (mt List.length_eq_zero_iff.mp n)
    cases e : w[w.length - 1] with
    | inl u => exact .inr ⟨u,(List.getElem?_eq_getElem last).trans (congrArg some e)⟩
    | inr y =>
      exfalso
      have at_last : w[w.length - 1]? = some (.inr y) := (List.getElem?_eq_getElem last).trans (congrArg some e)
      obtain ⟨i,hi,g⟩ := right_at w at_last
      have b := h i (place_lt hi)
      rw [g] at b
      obtain ⟨k,hk,t⟩ := left_exists w (List.getElem?_eq_getElem b)
      have c : k < w.length - 1 := by
        refine lt_of_le_of_ne (Nat.le_sub_one_of_lt (place_lt hk)) fun q ↦ ?_
        rw [q,at_last] at hk
        cases hk
      exact (before_lt w hk c).ne t

private theorem size_rights (w : Allowed T U) : (rights w.val).length = nodes U := by
  rw [w.property.1.2,place_length (post_range U)]

private theorem size_lefts (w : Allowed T U) : (lefts w.val).length = nodes T := by
  rw [w.property.1.1,place_length (pre_range T)]

private theorem card_of {p : Allowed T U → Prop} {q : Context.Layout T U → Prop} (h : ∀ w, p w ↔ q (toLayout w)) :
    Nat.card {x // q x} = Nat.card {w // p w} :=
  (Nat.card_congr ((Equiv.ofBijective toLayout toLayout_bijective).subtypeEquiv h)).symm

end PaperLower.Interleavings

namespace PaperLower
open Domino Domino.Motif PaperLower.Interleavings

/-- Section 2.3: B(T,U) is the number of all interleavings of T, read in preorder, with U, read in postorder, that
contain no forbidden crossing. -/
theorem B₂_interleavings (T U : Forest) : B₂ T U = Nat.card (Allowed T U) := by
  rw [B₂,← Eight.allCount_eq,Eight.allCount]
  exact congrArg (fun n : ℕ ↦ (n : ℝ)) (Nat.card_congr (Equiv.ofBijective toLayout toLayout_bijective)).symm

/-- Section 4.2: for D ≠ ∅ the number B°(D,H) counts the allowed interleavings of D with H whose first entry is a
vertex of H. This says that some vertex of H is placed at gap 0. -/
theorem B₀_interleavings {D : Forest} (hD : D ≠ .nil) (H : Forest) :
    B₀ D H = Nat.card {w : Allowed D H // ∃ v, w.val.head? = some (.inr v)} := by
  rw [B₀,ite_eq_right hD]
  refine card_of fun w ↦ (first_iff w.val).trans ?_
  rw [size_rights w]
  exact exists_congr fun i ↦ and_congr_right fun hi ↦ by rw [toLayout_gap w hi]

/-- Section 5.2: the factor of W is the number of allowed interleavings of T and U that are empty or end with a vertex
of T. -/
theorem Bₜ_interleavings (T U : Forest) :
    Bₜ T U = Nat.card {w : Allowed T U // w.val = [] ∨ ∃ u, w.val.getLast? = some (.inl u)} := by
  rw [Bₜ,Eight.blueCount]
  refine congrArg (fun n : ℕ ↦ (n : ℝ)) (card_of fun w ↦ (last_iff w.val).trans ?_)
  rw [size_rights w,size_lefts w]
  exact forall₂_congr fun i hi ↦ by rw [toLayout_gap w hi]

/-- info: 'PaperLower.B₂_interleavings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms B₂_interleavings

/-- info: 'PaperLower.B₀_interleavings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms B₀_interleavings

/-- info: 'PaperLower.Bₜ_interleavings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bₜ_interleavings

end PaperLower
