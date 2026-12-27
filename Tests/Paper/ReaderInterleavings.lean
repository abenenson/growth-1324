import Tests.Paper.Definitions
import Tests.Paper.AllowedInterleavings

/-! # Section 2.3, the number A(F,G) of allowed interleavings that end with a vertex of F

The vertices, the two orders, the interleavings and the forbidden crossing are those of `AllowedInterleavings`. The
library describes an interleaving for the upper bound by a word of two letters and tests the crossing on the brackets
of the two forests. The theorems say that this is the number of the page. -/

namespace PaperUpper
open PaperLower.Interleavings
open Domino.Checker.Direct.Cuts (nodes)

/-! ### Two copies of one type -/

/-- The library has one type of plane forests for each of the two bounds, with the same constructors. `lower` takes a
forest of the upper bound to the same forest in the lower bound. -/
def lower : StanleyWilf.Forest → Domino.Forest
  | .nil => .nil
  | .node c r => .node (lower c) (lower r)

theorem lower_bijective : Function.Bijective lower := by
  constructor
  · intro f
    induction f with
    | nil =>
      intro g e
      cases g with
      | nil => rfl
      | node c r =>
        have e' : Domino.Forest.nil = .node (lower c) (lower r) := e
        cases e'
    | node c r hc hr =>
      intro g e
      cases g with
      | nil =>
        have e' : Domino.Forest.node (lower c) (lower r) = .nil := e
        cases e'
      | node c' r' =>
        have e' : Domino.Forest.node (lower c) (lower r) = .node (lower c') (lower r') := e
        obtain ⟨a,b⟩ := Domino.Forest.node.inj e'
        rw [hc a,hr b]
  · intro g
    induction g with
    | nil => exact ⟨.nil,rfl⟩
    | node c r hc hr =>
      obtain ⟨c',a⟩ := hc
      obtain ⟨r',b⟩ := hr
      refine ⟨.node c' r',?_⟩
      change Domino.Forest.node (lower c') (lower r') = _
      rw [a,b]

private theorem lower_path (f : StanleyWilf.Forest) : (lower f).path = f.path := by
  induction f with
  | nil => rfl
  | node c r hc hr =>
    change true :: ((lower c).path ++ false :: (lower r).path) = true :: (c.path ++ false :: r.path)
    rw [hc,hr]

/-! ### Counting brackets -/

private theorem count_tt (l : List Bool) : (true :: l).count true = l.count true + 1 := by simp
private theorem count_tf (l : List Bool) : (true :: l).count false = l.count false := by simp
private theorem count_ft (l : List Bool) : (false :: l).count true = l.count true := by simp
private theorem count_ff (l : List Bool) : (false :: l).count false = l.count false + 1 := by simp

private theorem path_counts (T : Domino.Forest) : T.path.count true = nodes T ∧ T.path.count false = nodes T := by
  induction T with
  | nil => exact ⟨rfl,rfl⟩
  | node H G hH hG =>
    have t : (Domino.Forest.node H G).path.count true = H.path.count true + G.path.count true + 1 := by
      rw [Domino.Forest.path,count_tt,List.count_append,count_ft]
    have f : (Domino.Forest.node H G).path.count false = H.path.count false + (G.path.count false + 1) := by
      rw [Domino.Forest.path,count_tf,List.count_append,count_ff]
    rw [t,f,hH.1,hH.2,hG.1,hG.2]
    exact ⟨rfl,rfl⟩

private theorem complete (T : Domino.Forest) : Frames.Complete T.path := by
  induction T with
  | nil => exact Frames.nil
  | node H G hH hG => exact Frames.tree hH hG

/-- A complete word in front of a closing bracket is determined. -/
private theorem complete_unique {x y q r : List Bool} (hx : Frames.Complete x) (hy : Frames.Complete y)
    (e : x ++ false :: q = y ++ false :: r) : x = y := by
  obtain ⟨_,hx⟩ := hx
  induction hx generalizing y q r with
  | empty =>
    obtain ⟨_,hy⟩ := hy
    cases hy with
    | empty => rfl
    | tree _ _ => simp at e
  | @tree a b _ _ _ _ ia ib =>
    obtain ⟨_,hy⟩ := hy
    cases hy with
    | empty => simp at e
    | @tree c d _ _ hc hd =>
      have e₁ : a ++ false :: (b ++ false :: q) = c ++ false :: (d ++ false :: r) := by simpa using e
      have ac : a = c := ia ⟨_,hc⟩ e₁
      subst ac
      have e₂ : b ++ false :: q = d ++ false :: r := (List.cons.inj (List.append_cancel_left e₁)).2
      rw [ib ⟨_,hd⟩ e₂]

/-! ### The places of a vertex in the two orders -/

private def prePos : (T : Domino.Forest) → Vertex T → ℕ
  | .node _ _, .root => 0
  | .node H _, .inner v => prePos H v + 1
  | .node H G, .next v => nodes H + 1 + prePos G v

private def postPos : (T : Domino.Forest) → Vertex T → ℕ
  | .node H _, .root => nodes H
  | .node H _, .inner v => postPos H v
  | .node H G, .next v => nodes H + 1 + postPos G v

private theorem pre_range (T : Domino.Forest) : (preorder T).map (prePos T) = List.range (nodes T) := by
  induction T with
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
    refine congrArg₂ List.cons rfl (congrArg₂ (· ++ ·) rfl (List.map_congr_left fun i _ ↦ ?_))
    change nodes H + 1 + i = nodes H + i + 1
    omega

private theorem post_range (T : Domino.Forest) : (postorder T).map (postPos T) = List.range (nodes T) := by
  induction T with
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
    refine congrArg (List.range (nodes H) ++ ·) (congrArg₂ List.cons rfl (List.map_congr_left fun i _ ↦ ?_))
    change nodes H + 1 + i = nodes H + (i + 1)
    omega

private theorem range_length {γ : Type} {l : List γ} {f : γ → ℕ} {n : ℕ} (h : l.map f = List.range n) :
    l.length = n := by
  have e := congrArg List.length h
  rwa [List.length_map,List.length_range] at e

private theorem root_at {γ : Type} (a b : List γ) (x : γ) : (a ++ x :: b)[a.length]? = some x := by
  rw [List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

private theorem range_place {γ : Type} {l a b : List γ} {f : γ → ℕ} {n : ℕ} {v : γ} (h : l.map f = List.range n)
    (e : l = a ++ v :: b) : f v = a.length := by
  rw [e,List.map_append,List.map_cons] at h
  have k := root_at (a.map f) (b.map f) (f v)
  rw [h,List.length_map] at k
  obtain ⟨_,t⟩ := List.getElem?_eq_some_iff.mp k
  rw [List.getElem_range] at t
  exact t.symm

private theorem bounds (T : Domino.Forest) (v : Vertex T) : prePos T v < nodes T ∧ postPos T v < nodes T := by
  induction T with
  | nil => cases v
  | node H G hH hG =>
    rw [nodes]
    cases v with
    | root =>
      change 0 < _ ∧ nodes H < _
      omega
    | inner v =>
      obtain ⟨a,b⟩ := hH v
      change prePos H v + 1 < _ ∧ postPos H v < _
      omega
    | next v =>
      obtain ⟨a,b⟩ := hG v
      change nodes H + 1 + prePos G v < _ ∧ nodes H + 1 + postPos G v < _
      omega

private theorem pre_inj {T : Domino.Forest} (u v : Vertex T) (e : prePos T u = prePos T v) : u = v := by
  induction T with
  | nil => cases u
  | node H G hH hG =>
    cases u with
    | root =>
      cases v with
      | root => rfl
      | inner v =>
        change 0 = prePos H v + 1 at e
        omega
      | next v =>
        change 0 = nodes H + 1 + prePos G v at e
        omega
    | inner u =>
      have k := (bounds H u).1
      cases v with
      | root =>
        change prePos H u + 1 = 0 at e
        omega
      | inner v =>
        change prePos H u + 1 = prePos H v + 1 at e
        rw [hH u v (by omega)]
      | next v =>
        change prePos H u + 1 = nodes H + 1 + prePos G v at e
        omega
    | next u =>
      cases v with
      | root =>
        change nodes H + 1 + prePos G u = 0 at e
        omega
      | inner v =>
        have k := (bounds H v).1
        change nodes H + 1 + prePos G u = prePos H v + 1 at e
        omega
      | next v =>
        change nodes H + 1 + prePos G u = nodes H + 1 + prePos G v at e
        rw [hG u v (by omega)]

private theorem post_inj {T : Domino.Forest} (u v : Vertex T) (e : postPos T u = postPos T v) : u = v := by
  induction T with
  | nil => cases u
  | node H G hH hG =>
    cases u with
    | root =>
      cases v with
      | root => rfl
      | inner v =>
        have k := (bounds H v).2
        change nodes H = postPos H v at e
        omega
      | next v =>
        change nodes H = nodes H + 1 + postPos G v at e
        omega
    | inner u =>
      have k := (bounds H u).2
      cases v with
      | root =>
        change postPos H u = nodes H at e
        omega
      | inner v =>
        change postPos H u = postPos H v at e
        rw [hH u v e]
      | next v =>
        change postPos H u = nodes H + 1 + postPos G v at e
        omega
    | next u =>
      cases v with
      | root =>
        change nodes H + 1 + postPos G u = nodes H at e
        omega
      | inner v =>
        have k := (bounds H v).2
        change nodes H + 1 + postPos G u = postPos H v at e
        omega
      | next v =>
        change nodes H + 1 + postPos G u = nodes H + 1 + postPos G v at e
        rw [hG u v (by omega)]

/-! ### Descendants and brackets -/

/-- The brackets of a proper descendant lie inside those of its ancestor. -/
private theorem brackets_of {T : Domino.Forest} {x y : Vertex T} (h : Descendant x y) :
    SourceOrder.Encloses T.path (prePos T y) (prePos T x) ∧
      _root_.Crossing.Below T.path (postPos T x) (postPos T y) := by
  induction h with
  | @root H G x =>
    obtain ⟨a,b⟩ := bounds H x
    obtain ⟨ht,hf⟩ := path_counts H
    refine ⟨⟨[],H.path,G.path,rfl,complete H,rfl,Nat.succ_pos _,?_⟩,
      ⟨[],H.path,G.path,rfl,complete H,Nat.zero_le _,b,?_⟩⟩
    · change prePos H x + 1 ≤ 0 + H.path.count true
      omega
    · change nodes H = 0 + H.path.count false
      omega
  | @inner H G x y _ ih =>
    obtain ⟨⟨p,a,q,e,c,i,l,k⟩,⟨p',a',q',e',c',i',l',k'⟩⟩ := ih
    refine ⟨⟨true :: p,a,q ++ false :: G.path,?_,c,?_,Nat.succ_lt_succ l,?_⟩,
      ⟨true :: p',a',q' ++ false :: G.path,?_,c',?_,l',?_⟩⟩
    · rw [Domino.Forest.path,e]
      simp
    · exact (congrArg (· + 1) i).trans (count_tt p).symm
    · change prePos H x + 1 ≤ prePos H y + 1 + a.count true
      omega
    · rw [Domino.Forest.path,e']
      simp
    · rw [count_tf]
      exact i'
    · rw [count_tf]
      exact k'
  | @next H G x y _ ih =>
    obtain ⟨⟨p,a,q,e,c,i,l,k⟩,⟨p',a',q',e',c',i',l',k'⟩⟩ := ih
    obtain ⟨ht,hf⟩ := path_counts H
    have n : (true :: (H.path ++ false :: p)).count true = nodes H + p.count true + 1 := by
      rw [count_tt,List.count_append,count_ft,ht]
    have n' : (true :: (H.path ++ false :: p')).count false = nodes H + (p'.count false + 1) := by
      rw [count_tf,List.count_append,count_ff,hf]
    refine ⟨⟨true :: (H.path ++ false :: p),a,q,?_,c,?_,Nat.add_lt_add_left l (nodes H + 1),?_⟩,
      ⟨true :: (H.path ++ false :: p'),a',q',?_,c',?_,Nat.add_lt_add_left l' (nodes H + 1),?_⟩⟩
    · rw [Domino.Forest.path,e]
      simp
    · rw [n]
      change nodes H + 1 + prePos G y = _
      omega
    · change nodes H + 1 + prePos G x ≤ nodes H + 1 + prePos G y + a.count true
      omega
    · rw [Domino.Forest.path,e']
      simp
    · rw [n']
      change _ ≤ nodes H + 1 + postPos G x
      omega
    · rw [n']
      change nodes H + 1 + postPos G y = _
      omega

/-- A pair of matching brackets belongs to a vertex, and the brackets between them to its proper descendants. -/
private theorem vertex_of (T : Domino.Forest) : ∀ {p x q : List Bool}, T.path = p ++ true :: (x ++ false :: q) →
    Frames.Complete x → ∃ v : Vertex T, prePos T v = p.count true ∧ postPos T v = p.count false + x.count false ∧
      (∀ u, prePos T v < prePos T u → prePos T u ≤ prePos T v + x.count true → Descendant u v) ∧
      ∀ u, p.count false ≤ postPos T u → postPos T u < postPos T v → Descendant u v := by
  induction T with
  | nil =>
    intro p x q e _
    simp [Domino.Forest.path] at e
  | node H G hH hG =>
    intro p x q e cx
    obtain ⟨ht,hf⟩ := path_counts H
    rw [Domino.Forest.path] at e
    cases p with
    | nil =>
      have e' : H.path ++ false :: G.path = x ++ false :: q := by simpa using e
      have hx : H.path = x := complete_unique (complete H) cx e'
      rw [hx] at ht hf
      refine ⟨.root,rfl,?_,?_,?_⟩
      · change nodes H = 0 + x.count false
        omega
      · intro u a b
        cases u with
        | root => exact absurd a (lt_irrefl _)
        | inner u => exact .root u
        | next u =>
          exfalso
          change nodes H + 1 + prePos G u ≤ 0 + x.count true at b
          omega
      · intro u _ b
        cases u with
        | root => exact absurd b (lt_irrefl _)
        | inner u => exact .root u
        | next u =>
          exfalso
          change nodes H + 1 + postPos G u < nodes H at b
          omega
    | cons d p =>
      have e₁ : true = d ∧ H.path ++ false :: G.path = p ++ true :: (x ++ false :: q) := by simpa using e
      obtain ⟨rfl,e₂⟩ := e₁
      rw [count_tt,count_tf]
      rcases List.append_eq_append_iff.mp e₂ with ⟨t,hp,hr⟩ | ⟨t,hp,hr⟩
      · cases t with
        | nil => simp at hr
        | cons d t =>
          have hr' : false = d ∧ G.path = t ++ true :: (x ++ false :: q) := by simpa using hr
          obtain ⟨rfl,hr'⟩ := hr'
          obtain ⟨v,a,b,k,m⟩ := hG hr' cx
          have n : p.count true = nodes H + t.count true := by rw [hp,List.count_append,count_ft,ht]
          have n' : p.count false = nodes H + (t.count false + 1) := by rw [hp,List.count_append,count_ff,hf]
          refine ⟨.next v,?_,?_,?_,?_⟩
          · change nodes H + 1 + prePos G v = _
            omega
          · change nodes H + 1 + postPos G v = _
            omega
          · intro u h₁ h₂
            cases u with
            | root =>
              change nodes H + 1 + prePos G v < 0 at h₁
              omega
            | inner u =>
              have o := (bounds H u).1
              change nodes H + 1 + prePos G v < prePos H u + 1 at h₁
              omega
            | next u =>
              change nodes H + 1 + prePos G v < nodes H + 1 + prePos G u at h₁
              change nodes H + 1 + prePos G u ≤ nodes H + 1 + prePos G v + x.count true at h₂
              exact .next (k u (by omega) (by omega))
          · intro u h₁ h₂
            cases u with
            | root =>
              change _ ≤ nodes H at h₁
              omega
            | inner u =>
              have o := (bounds H u).2
              change _ ≤ postPos H u at h₁
              omega
            | next u =>
              change _ ≤ nodes H + 1 + postPos G u at h₁
              change nodes H + 1 + postPos G u < nodes H + 1 + postPos G v at h₂
              exact .next (m u (by omega) (by omega))
      · cases t with
        | nil => simp at hr
        | cons d t =>
          have hr' : true = d ∧ x ++ false :: q = t ++ false :: G.path := by simpa using hr
          obtain ⟨rfl,hr'⟩ := hr'
          obtain ⟨y,s,hy,cy⟩ := SourceOrder.matching (complete H) hp
          have hx : x = y := by
            refine complete_unique (q := q) (r := s ++ false :: G.path) cx cy ?_
            rw [hr',hy]
            simp
          rw [hy,← hx] at hp
          obtain ⟨v,a,b,k,m⟩ := hH hp cx
          have n : nodes H = p.count true + (x.count true + s.count true + 1) := by
            rw [← ht,hp,List.count_append,count_tt,List.count_append,count_ft]
          have n' : nodes H = p.count false + (x.count false + (s.count false + 1)) := by
            rw [← hf,hp,List.count_append,count_tf,List.count_append,count_ff]
          refine ⟨.inner v,?_,b,?_,?_⟩
          · change prePos H v + 1 = _
            omega
          · intro u h₁ h₂
            cases u with
            | root =>
              change prePos H v + 1 < 0 at h₁
              omega
            | inner u =>
              change prePos H v + 1 < prePos H u + 1 at h₁
              change prePos H u + 1 ≤ prePos H v + 1 + x.count true at h₂
              exact .inner (k u (by omega) (by omega))
            | next u =>
              change nodes H + 1 + prePos G u ≤ prePos H v + 1 + x.count true at h₂
              omega
          · intro u h₁ h₂
            cases u with
            | root =>
              change nodes H < postPos H v at h₂
              omega
            | inner u => exact .inner (m u h₁ h₂)
            | next u =>
              change nodes H + 1 + postPos G u < postPos H v at h₂
              omega

private theorem descendant_of_encloses {T : Domino.Forest} {x y : Vertex T}
    (h : SourceOrder.Encloses T.path (prePos T y) (prePos T x)) : Descendant x y := by
  obtain ⟨p,a,q,e,c,h₁,h₂,h₃⟩ := h
  obtain ⟨v,i,_,k,_⟩ := vertex_of T e c
  have t : v = y := pre_inj v y (i.trans h₁.symm)
  rw [t] at k
  exact k x h₂ h₃

private theorem descendant_of_below {T : Domino.Forest} {x y : Vertex T}
    (h : _root_.Crossing.Below T.path (postPos T x) (postPos T y)) : Descendant x y := by
  obtain ⟨p,a,q,e,c,h₁,h₂,h₃⟩ := h
  obtain ⟨v,_,i,_,k⟩ := vertex_of T e c
  have t : v = y := post_inj v y (i.trans h₃.symm)
  rw [t] at k
  exact k x h₁ h₂

/-! ### Joint sequences and words of two letters -/

section
variable {α β : Type}

/-- The word of a joint sequence: `true` for the first forest and `false` for the second. -/
private def letters (w : List (α ⊕ β)) : List Bool := w.map Sum.isLeft

private theorem letters_left (a b : List (α ⊕ β)) (x : α) :
    letters (a ++ Sum.inl x :: b) = letters a ++ true :: letters b := by
  simp [letters]

private theorem letters_right (a b : List (α ⊕ β)) (x : β) :
    letters (a ++ Sum.inr x :: b) = letters a ++ false :: letters b := by
  simp [letters]

private theorem letters_count (w : List (α ⊕ β)) :
    (letters w).count true = (lefts w).length ∧ (letters w).count false = (rights w).length := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons e w ih =>
    cases e with
    | inl x =>
      change (true :: letters w).count true = (lefts w).length + 1 ∧
        (true :: letters w).count false = (rights w).length
      rw [count_tt,count_tf,ih.1,ih.2]
      exact ⟨rfl,rfl⟩
    | inr x =>
      change (false :: letters w).count true = (lefts w).length ∧
        (false :: letters w).count false = (rights w).length + 1
      rw [count_ft,count_ff,ih.1,ih.2]
      exact ⟨rfl,rfl⟩

private theorem lefts_split (a b : List (α ⊕ β)) (x : α) :
    lefts (a ++ Sum.inl x :: b) = lefts a ++ x :: lefts b := by
  rw [lefts,List.filterMap_append]
  rfl

private theorem rights_split (a b : List (α ⊕ β)) (x : β) :
    rights (a ++ Sum.inr x :: b) = rights a ++ x :: rights b := by
  rw [rights,List.filterMap_append]
  rfl

private theorem letters_ext (w w' : List (α ⊕ β)) (e : letters w = letters w') (a : lefts w = lefts w')
    (b : rights w = rights w') : w = w' := by
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil => rfl
    | cons y w' => exact absurd e (by simp [letters])
  | cons x w ih =>
    cases w' with
    | nil => exact absurd e (by simp [letters])
    | cons y w' =>
      have e' : x.isLeft :: letters w = y.isLeft :: letters w' := e
      obtain ⟨c,d⟩ := List.cons.inj e'
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          have a' : x :: lefts w = y :: lefts w' := a
          obtain ⟨p,q⟩ := List.cons.inj a'
          rw [p,ih w' d q b]
        | inr y => exact absurd c (by simp)
      | inr x =>
        cases y with
        | inl y => exact absurd c (by simp)
        | inr y =>
          have b' : x :: rights w = y :: rights w' := b
          obtain ⟨p,q⟩ := List.cons.inj b'
          rw [p,ih w' d a q]

private theorem exists_letters (s : List Bool) : ∀ (a : List α) (b : List β), s.count true = a.length →
    s.count false = b.length → ∃ w : List (α ⊕ β), letters w = s ∧ lefts w = a ∧ rights w = b := by
  induction s with
  | nil =>
    intro a b h k
    have ha : a = [] := List.length_eq_zero_iff.mp (h.symm.trans List.count_nil)
    have hb : b = [] := List.length_eq_zero_iff.mp (k.symm.trans List.count_nil)
    rw [ha,hb]
    exact ⟨[],rfl,rfl,rfl⟩
  | cons c s ih =>
    intro a b h k
    cases c with
    | true =>
      rw [count_tt] at h
      rw [count_tf] at k
      cases a with
      | nil => exact absurd h (Nat.succ_ne_zero _)
      | cons x a =>
        obtain ⟨w,i,j,l⟩ := ih a b (Nat.succ.inj h) k
        exact ⟨Sum.inl x :: w,congrArg (List.cons true) i,congrArg (List.cons x) j,l⟩
    | false =>
      rw [count_ft] at h
      rw [count_ff] at k
      cases b with
      | nil => exact absurd k (Nat.succ_ne_zero _)
      | cons x b =>
        obtain ⟨w,i,j,l⟩ := ih a b h (Nat.succ.inj k)
        exact ⟨Sum.inr x :: w,congrArg (List.cons false) i,j,congrArg (List.cons x) l⟩

private theorem cut_left {w : List (α ⊕ β)} {p q : List Bool} (e : letters w = p ++ true :: q) :
    ∃ a x b, w = a ++ Sum.inl x :: b ∧ letters a = p ∧ letters b = q := by
  obtain ⟨a,t,h,ha,ht⟩ := List.map_eq_append_iff.mp e
  obtain ⟨y,b,k,hy,hb⟩ := List.map_eq_cons_iff.mp ht
  cases y with
  | inl x => exact ⟨a,x,b,by rw [h,k],ha,hb⟩
  | inr x => exact absurd hy (by simp)

private theorem cut_right {w : List (α ⊕ β)} {p q : List Bool} (e : letters w = p ++ false :: q) :
    ∃ a x b, w = a ++ Sum.inr x :: b ∧ letters a = p ∧ letters b = q := by
  obtain ⟨a,t,h,ha,ht⟩ := List.map_eq_append_iff.mp e
  obtain ⟨y,b,k,hy,hb⟩ := List.map_eq_cons_iff.mp ht
  cases y with
  | inl x => exact absurd hy (by simp)
  | inr x => exact ⟨a,x,b,by rw [h,k],ha,hb⟩

private theorem ends_iff (w : List (α ⊕ β)) :
    Placement.Ends (letters w) ↔ w = [] ∨ ∃ x, w.getLast? = some (Sum.inl x) := by
  rw [Placement.Ends,letters,List.map_eq_nil_iff,List.getLast?_map]
  refine or_congr Iff.rfl ⟨fun h ↦ ?_,fun ⟨x,h⟩ ↦ ?_⟩
  · obtain ⟨y,hy,t⟩ := Option.map_eq_some_iff.mp h
    cases y with
    | inl x => exact ⟨x,hy⟩
    | inr x => exact absurd t (by simp)
  · exact congrArg (Option.map Sum.isLeft) h

end

section
variable {γ : Type}

private theorem split_at {w : List γ} {i : ℕ} {x : γ} (h : w[i]? = some x) :
    ∃ a b, w = a ++ x :: b ∧ a.length = i := by
  induction w generalizing i with
  | nil => simp at h
  | cons y w ih =>
    cases i with
    | zero =>
      have e : y = x := by simpa using h
      exact ⟨[],w,congrArg (· :: w) e,rfl⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      obtain ⟨a,b,e,n⟩ := ih h
      exact ⟨y :: a,b,congrArg (List.cons y) e,congrArg (· + 1) n⟩

private theorem split_later {w a b : List γ} {x y : γ} {j : ℕ} (e : w = a ++ x :: b) (lt : a.length < j)
    (h : w[j]? = some y) : ∃ c d, b = c ++ y :: d ∧ w = (a ++ x :: c) ++ y :: d ∧ (a ++ x :: c).length = j := by
  have s : j - a.length = (j - a.length - 1) + 1 := by omega
  rw [e,List.getElem?_append_right lt.le,s,List.getElem?_cons_succ] at h
  obtain ⟨c,d,k,n⟩ := split_at h
  refine ⟨c,d,k,by rw [e,k]; simp,?_⟩
  rw [List.length_append,List.length_cons]
  omega

private theorem at_split {w a b : List γ} {x : γ} (e : w = a ++ x :: b) : w[a.length]? = some x := by
  rw [e]
  exact root_at a b x

private theorem longer (a b : List γ) (x : γ) : a.length < (a ++ x :: b).length := by
  rw [List.length_append,List.length_cons]
  omega

end

variable {T U : Domino.Forest}

/-- The four vertices of a crossing cut the joint sequence into five parts. -/
private theorem crossing_iff (w : List (Vertex T ⊕ Vertex U)) : PaperLower.Interleavings.Crossing w ↔
    ∃ (p l b r q : List (Vertex T ⊕ Vertex U)) (v v' : Vertex U) (u u' : Vertex T),
      w = p ++ Sum.inr v :: (l ++ Sum.inl u :: (b ++ Sum.inr v' :: (r ++ Sum.inl u' :: q))) ∧
      Descendant v v' ∧ Descendant u' u := by
  constructor
  · rintro ⟨i,j,k,l,v,v',u,u',ij,jk,kl,hi,hj,hk,hl,dv,du⟩
    obtain ⟨p,s₁,e₁,n₁⟩ := split_at hi
    obtain ⟨c,s₂,f₂,e₂,n₂⟩ := split_later e₁ (n₁.trans_lt ij) hj
    obtain ⟨m,s₃,f₃,e₃,n₃⟩ := split_later e₂ (n₂.trans_lt jk) hk
    obtain ⟨r,q,f₄,_,_⟩ := split_later e₃ (n₃.trans_lt kl) hl
    exact ⟨p,c,m,r,q,v,v',u,u',by rw [e₁,f₂,f₃,f₄],dv,du⟩
  · rintro ⟨p,l,b,r,q,v,v',u,u',e₁,dv,du⟩
    have e₂ : w = (p ++ Sum.inr v :: l) ++ Sum.inl u :: (b ++ Sum.inr v' :: (r ++ Sum.inl u' :: q)) := by
      rw [e₁]
      simp
    have e₃ : w = ((p ++ Sum.inr v :: l) ++ Sum.inl u :: b) ++ Sum.inr v' :: (r ++ Sum.inl u' :: q) := by
      rw [e₁]
      simp
    have e₄ : w = (((p ++ Sum.inr v :: l) ++ Sum.inl u :: b) ++ Sum.inr v' :: r) ++ Sum.inl u' :: q := by
      rw [e₁]
      simp
    exact ⟨_,_,_,_,v,v',u,u',longer p l (Sum.inr v),
      longer (p ++ Sum.inr v :: l) b (Sum.inl u),longer _ r (Sum.inr v'),at_split e₁,at_split e₂,at_split e₃,
      at_split e₄,dv,du⟩

private theorem left_place {w a b : List (Vertex T ⊕ Vertex U)} {x : Vertex T} (h : lefts w = preorder T)
    (e : w = a ++ Sum.inl x :: b) : prePos T x = (letters a).count true := by
  rw [e,lefts_split] at h
  rw [(letters_count a).1]
  exact range_place (pre_range T) h.symm

private theorem right_place {w a b : List (Vertex T ⊕ Vertex U)} {x : Vertex U} (h : rights w = postorder U)
    (e : w = a ++ Sum.inr x :: b) : postPos U x = (letters a).count false := by
  rw [e,rights_split] at h
  rw [(letters_count a).2]
  exact range_place (post_range U) h.symm

/-- The crossing rule of the library for the word is the crossing of the page. -/
private theorem four_iff {w : List (Vertex T ⊕ Vertex U)} (hT : lefts w = preorder T) (hU : rights w = postorder U) :
    SourceOrder.Four T.path U.path (letters w) ↔ PaperLower.Interleavings.Crossing w := by
  -- the places of the four vertices, counted in the word
  have places {p l b r q : List (Vertex T ⊕ Vertex U)} {v v' : Vertex U} {u u' : Vertex T}
      (e₁ : w = p ++ Sum.inr v :: (l ++ Sum.inl u :: (b ++ Sum.inr v' :: (r ++ Sum.inl u' :: q)))) :
      postPos U v = (letters p).count false ∧
      postPos U v' = (letters p ++ false :: letters l).count false + (letters b).count false ∧
      prePos T u = (letters p ++ false :: letters l).count true ∧
      prePos T u' = (letters p ++ false :: letters l).count true + 1 + (letters b).count true +
        (letters r).count true := by
    have e₂ : w = (p ++ Sum.inr v :: l) ++ Sum.inl u :: (b ++ Sum.inr v' :: (r ++ Sum.inl u' :: q)) := by
      rw [e₁]
      simp
    have e₃ : w = ((p ++ Sum.inr v :: l) ++ Sum.inl u :: b) ++ Sum.inr v' :: (r ++ Sum.inl u' :: q) := by
      rw [e₁]
      simp
    have e₄ : w = (((p ++ Sum.inr v :: l) ++ Sum.inl u :: b) ++ Sum.inr v' :: r) ++ Sum.inl u' :: q := by
      rw [e₁]
      simp
    have i₂ := left_place hT e₂
    have i₃ := right_place hU e₃
    have i₄ := left_place hT e₄
    rw [letters_right] at i₂
    rw [letters_left,letters_right,List.count_append,count_tf] at i₃
    rw [letters_right,letters_left,letters_right,List.count_append,count_ft,List.count_append,count_tt] at i₄
    refine ⟨right_place hU e₁,i₃,i₂,?_⟩
    omega
  constructor
  · rintro ⟨p',l',b',r',q',e,down,up⟩
    obtain ⟨p,v,s₁,e₁,hp,h₁⟩ := cut_right e
    obtain ⟨l,u,s₂,e₂,hl,h₂⟩ := cut_left h₁
    obtain ⟨b,v',s₃,e₃,hb,h₃⟩ := cut_right h₂
    obtain ⟨r,u',q,e₄,hr,_⟩ := cut_left h₃
    have k : w = p ++ Sum.inr v :: (l ++ Sum.inl u :: (b ++ Sum.inr v' :: (r ++ Sum.inl u' :: q))) := by
      rw [e₁,e₂,e₃,e₄]
    obtain ⟨i₁,i₂,i₃,i₄⟩ := places k
    rw [← hp,← hl,← hb,← i₁,← i₂] at down
    rw [← hp,← hl,← hb,← hr,← i₄,← i₃] at up
    exact (crossing_iff w).mpr ⟨p,l,b,r,q,v,v',u,u',k,descendant_of_below down,descendant_of_encloses up⟩
  · intro h
    obtain ⟨p,l,b,r,q,v,v',u,u',k,dv,du⟩ := (crossing_iff w).mp h
    obtain ⟨i₁,i₂,i₃,i₄⟩ := places k
    refine ⟨letters p,letters l,letters b,letters r,letters q,?_,?_,?_⟩
    · rw [k,letters_right,letters_left,letters_right,letters_left]
    · rw [← i₁,← i₂]
      exact (brackets_of dv).2
    · rw [← i₄,← i₃]
      exact (brackets_of du).1

/-! ### The number A(F,G) -/

/-- The allowed interleavings of T and U that are empty or end with a vertex of T. -/
private abbrev Ending (T U : Domino.Forest) :=
  {w : Allowed T U // w.val = [] ∨ ∃ u, w.val.getLast? = some (Sum.inl u)}

private theorem ordered_iff (F G : StanleyWilf.Forest) (s : List Bool) :
    Placement.Ordered F.mirror G.mirror s ↔
      s.count true = nodes (lower F) ∧ s.count false = nodes (lower G) ∧ Placement.Ends s := by
  rw [GapOrder.byVertices,StanleyWilf.Forest.mirror_mirror,StanleyWilf.Forest.mirror_mirror,← lower_path F,
    ← lower_path G,(path_counts (lower F)).1,(path_counts (lower G)).2]

private theorem four_mirror (F G : StanleyWilf.Forest) (s : List Bool) :
    SourceOrder.Four F.mirror.mirror.path G.mirror.mirror.path s ↔
      SourceOrder.Four (lower F).path (lower G).path s := by
  rw [StanleyWilf.Forest.mirror_mirror,StanleyWilf.Forest.mirror_mirror,lower_path,lower_path]

private noncomputable def toFiber (F G : StanleyWilf.Forest) (w : Ending (lower F) (lower G)) :
    Charge.Fiber F.mirror G.mirror :=
  ⟨⟨⟨F.mirror,G.mirror,letters w.val.val,(ordered_iff F G _).mpr
      ⟨by rw [(letters_count _).1,w.val.property.1.1,range_length (pre_range _)],
        by rw [(letters_count _).2,w.val.property.1.2,range_length (post_range _)],(ends_iff _).mpr w.property⟩,
    fun h ↦ w.val.property.2 ((four_iff w.val.property.1.1 w.val.property.1.2).mp ((four_mirror F G _).mp h))⟩,
    rfl⟩,rfl⟩

private theorem toFiber_bijective (F G : StanleyWilf.Forest) : Function.Bijective (toFiber F G) := by
  constructor
  · intro a b e
    have m : letters a.val.val = letters b.val.val :=
      congrArg (fun x : Charge.Fiber F.mirror G.mirror ↦ x.val.val.mask) e
    exact Subtype.ext (Subtype.ext (letters_ext _ _ m (a.val.property.1.1.trans b.val.property.1.1.symm)
      (a.val.property.1.2.trans b.val.property.1.2.symm)))
  · rintro ⟨⟨⟨f,g,s,o,no⟩,e₁⟩,e₂⟩
    change f = F.mirror at e₁
    change g = G.mirror at e₂
    subst e₁
    subst e₂
    obtain ⟨i,j,k⟩ := (ordered_iff F G s).mp o
    obtain ⟨w,hs,hF,hG⟩ := exists_letters s (preorder (lower F)) (postorder (lower G))
      (i.trans (range_length (pre_range _)).symm) (j.trans (range_length (post_range _)).symm)
    subst hs
    exact ⟨⟨⟨w,⟨hF,hG⟩,fun h ↦ no ((four_mirror F G _).mpr ((four_iff hF hG).mpr h))⟩,(ends_iff w).mp k⟩,rfl⟩

/-- Section 2.3: A(F,G) is the number of the allowed interleavings of F, read in preorder, with G, read in postorder,
that are empty or end with a vertex of F. The empty one occurs only for F = G = ∅. -/
theorem A_interleavings (F G : StanleyWilf.Forest) :
    A F G = Nat.card {w : Allowed (lower F) (lower G) // w.val = [] ∨ ∃ u, w.val.getLast? = some (Sum.inl u)} := by
  rw [A,Charge.multiplicity]
  exact (Nat.card_congr (Equiv.ofBijective (toFiber F G) (toFiber_bijective F G))).symm

/-- Section 2.3: A(F,∅) = 1. -/
theorem A_empty (F : StanleyWilf.Forest) : A F .nil = 1 := Charge.emptyUnique F.mirror

/-- info: 'PaperUpper.lower_bijective' does not depend on any axioms -/
#guard_msgs in
#print axioms lower_bijective

/-- info: 'PaperUpper.A_interleavings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms A_interleavings

/-- info: 'PaperUpper.A_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms A_empty

end PaperUpper
