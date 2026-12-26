import Growth1324.Upper.Layers.LayerGrowth
import Growth1324.Shared.Traversal

open StanleyWilf RootCut
noncomputable section
namespace Walk

variable {A : Type}

/-- True picks the outgoing layer, false the next incoming layer. -/
inductive Weave : List Bool → List A → List A → List A → Prop
  | nil : Weave [] [] [] []
  | first {w u v r} (b : A) : Weave w u v r → Weave (true::w) (b::u) v (b::r)
  | second {w u v r} (b : A) : Weave w u v r → Weave (false::w) u (b::v) (b::r)

theorem weave_len {w u v r} (s : Weave (A := A) w u v r) :
    r.length = w.length ∧ v.length = w.count false := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | first x _ ih => simp [ih.1,ih.2]
  | second x _ ih => simp [ih.1,ih.2]

theorem weave_unique {w u v r a b c} (s : Weave (A := A) w u v r)
    (t : Weave w a b c) : r = c ↔ u = a ∧ v = b := by
  induction s generalizing a b c with
  | nil => cases t; simp
  | first x s ih =>
    cases t with
    | first y t => simp only [List.cons.injEq,ih t,and_assoc]
  | second x s ih =>
    cases t with
    | second y t => simp only [List.cons.injEq,ih t,and_left_comm]

/-- Within each layer the outgoing list is preorder on the mirrored forest. The incoming
list is its closing order, hence reverse preorder on the source forest. -/
def Layout : Forest → List Edge → List A → List A → Prop
  | f, [], out, incoming => Tracks f.mirror out incoming.reverse
  | f, a::l, out, incoming =>
    a.first = f ∧ 0 < cost a ∧
    ∃ u v j merged p q, Tracks f.mirror u v.reverse ∧
      Weave a.mask u j merged ∧ out = merged ++ q ∧ incoming = v ++ p ∧
      Layout a.second l p (j ++ q)

theorem track_len {f : Forest} {u v : List A} (t : Tracks f.mirror u v.reverse) :
    v.length = vertices f := by
  have h := GapOrder.countOpens (f.mirror.word 0)
  rw [Placement.preorder,t.length] at h
  have e := t.perm.length_eq
  rw [List.length_reverse] at e
  exact e.symm.trans (h.symm.trans (Charge.reflected _))

theorem layout_size {l : List Edge} {f : Forest} {o i : List A} (h : Layout f l o i) :
    Linked f l ∧ o.length = vertices f + weight cost l ∧
      i.length = vertices f + weight cost l := by
  induction l generalizing f o i with
  | nil =>
    rw [Layout] at h
    have a := track_len h
    have b := h.perm.length_eq
    rw [List.length_reverse] at b
    exact ⟨trivial,b.trans a,a⟩
  | cons a l ih =>
    rw [Layout] at h
    obtain ⟨eq,pos,u,v,j,r,p,q,t,s,rfl,rfl,tail⟩ := h
    obtain ⟨link,b,c⟩ := ih tail
    have d := track_len t
    obtain ⟨e,g⟩ := weave_len s
    have dim := Charge.dimensions (⟨⟨a,eq⟩,rfl⟩ : Charge.Fiber f a.second)
    change a.mask.count true = vertices f ∧ a.mask.count false = vertices a.second at dim
    rw [Charge.maskLength,dim.1,dim.2] at e
    rw [dim.2] at g
    rw [List.length_append] at c
    refine ⟨⟨eq,pos,link⟩,?_⟩
    rw [List.length_append,List.length_append]
    change _ = vertices f + (vertices a.second + weight cost l) ∧
      _ = vertices f + (vertices a.second + weight cost l)
    omega

theorem layout_unique {l : List Edge} {f : Forest} {o i p q : List A}
    (h : Layout f l o i) (k : Layout f l p q) : o = p ↔ i = q := by
  induction l generalizing f o i p q with
  | nil =>
    rw [Layout] at h k
    constructor
    · rintro rfl
      exact List.reverse_inj.mp (h.unique k)
    rintro rfl
    exact h.reflect.unique k.reflect
  | cons a l ih =>
    rw [Layout] at h k
    obtain ⟨_,_,u,v,j,r,b,c,t,s,rfl,rfl,h⟩ := h
    obtain ⟨_,_,U,V,J,R,B,C,T,S,rfl,rfl,k⟩ := k
    have tail := ih h k
    have e := weave_unique s S
    obtain ⟨rlen,jlen⟩ := weave_len s
    obtain ⟨Rlen,Jlen⟩ := weave_len S
    constructor
    · intro eq
      obtain ⟨hr,hc⟩ := List.append_inj eq (rlen.trans Rlen.symm)
      obtain ⟨hu,hj⟩ := e.mp hr
      subst U
      have hv := List.reverse_inj.mp (t.unique T)
      have hb := tail.mpr (by rw [hj,hc])
      rw [hv,hb]
    intro eq
    obtain ⟨hv,hb⟩ := List.append_inj eq ((track_len t).trans (track_len T).symm)
    obtain ⟨hj,hc⟩ := List.append_inj (tail.mp hb) (jlen.trans Jlen.symm)
    subst V
    have hr := e.mpr ⟨t.reflect.unique T.reflect,hj⟩
    rw [hr,hc]

/-- Start at the first position. The first shuffle runs in decreasing
value order. The next runs in increasing position order. -/
def Represents (p : Block) (l : List Edge) :=
  Layout leaf l ((List.finRange p.1).reverse.map p.2.val.symm) (List.finRange p.1)

theorem represented_size {p : Block} {l} (h : Represents p l) :
    Linked leaf l ∧ lengthOf l = p.1 := by
  obtain ⟨link,_,a⟩ := layout_size h
  rw [List.length_finRange] at a
  exact ⟨link,a.symm⟩

theorem reconstruct {p q : Block} {l} (h : Represents p l) (k : Represents q l) : p = q := by
  obtain ⟨n,p⟩ := p
  obtain ⟨m,q⟩ := q
  have e : n = m := (represented_size h).2.symm.trans (represented_size k).2
  subst m
  have eq := (layout_unique h k).mpr rfl
  have a : p.val.symm = q.val.symm := by
    apply Equiv.ext
    intro j
    exact List.map_inj_left.mp eq j (by simp)
  have b : p = q := Subtype.ext (congrArg Equiv.symm a)
  rw [b]

/-- Existence alone suffices. No uniqueness or enumerative input. -/
def Coverage := ∀ p : Piece, ∃ l, Represents p.val l

def fromLayouts (h : Coverage) : LayerEncoding where
  code p := Classical.choose (h p)
  legal p := (represented_size (Classical.choose_spec (h p))).1
  size p := (represented_size (Classical.choose_spec (h p))).2
  inj := by
    intro p q e
    apply Subtype.ext
    have t := Classical.choose_spec (h p)
    change Classical.choose (h p) = Classical.choose (h q) at e
    rw [e] at t
    exact reconstruct t (Classical.choose_spec (h q))

theorem fromCoverage (h : Coverage) (D : Input) (hr : ratio D < 1)
    (hx : x D.α D.y = 1000 / 11999) : Bound 12 := by
  exact (target (fromLayouts h) D hr hx).2

end Walk
