import Growth1324.Upper.Layers.CommonAnchors

open StanleyWilf RootCut Placement Frames Contour SourceOrder Crossing
namespace Walk

variable {A : Type} {f : Forest} {u v : List A}

theorem close_unique {x y r s : Word} (a : Complete x) (b : Complete y)
    (e : x ++ false :: r = y ++ false :: s) : x = y := by
  rcases List.append_eq_append_iff.mp e with ⟨z,rfl,h⟩ | ⟨z,rfl,h⟩
  · cases z with
    | nil => simp
    | cons t z =>
      obtain ⟨rfl,_⟩ := List.cons.inj h
      exact (noBare b a).elim
  cases z with
  | nil => simp
  | cons t z =>
    obtain ⟨rfl,_⟩ := List.cons.inj h
    exact (noBare a b).elim

theorem lengths (t : Tracks f u v) :
    f.path.count true = u.length ∧ f.path.count false = v.length := by
  have c := GapOrder.countOpens (f.word 0)
  simp [Forest.expand_word,t.length] at c
  exact ⟨c,(Charge.closes _).trans (c.trans t.perm.length_eq)⟩

/-- The two traversals mark the same vertex with matching sets of interior vertices and the specified prefix and interior lengths. -/
def Mark (u v : List A) (p x : Word) :=
  ∃ (a : A) (l c r d e t : List A), u = l ++ a :: (c ++ r) ∧ v = d ++ (e ++ a :: t) ∧
    (∀ i, i ∈ c ↔ i ∈ e) ∧ l.length = p.count true ∧ d.length = p.count false ∧
    c.length = x.count true ∧ e.length = x.count false

theorem mark (t : Tracks f u v) {p x q : Word} (cx : Complete x)
    (eq : f.path = p ++ true :: (x ++ false :: q)) : Mark u v.reverse p x := by
  induction t generalizing p x q with
  | nil => simp [Forest.path] at eq
  | @node f g u v w z a child rest ih ir =>
    rw [Forest.path] at eq
    simp only [List.reverse_append,List.reverse_cons]
    rcases List.cons_eq_append_iff.mp eq with ⟨rfl,e⟩ | ⟨s,rfl,e⟩
    · have ex := close_unique cx (balanced f) (List.cons.inj e).2
      subst x
      obtain ⟨ct,cf⟩ := lengths child
      refine ⟨a,[],u,w,[],v.reverse,z.reverse,rfl,by simp,?_,rfl,rfl,ct.symm,?_⟩
      · intro i
        simp only [List.mem_reverse,child.perm.mem_iff]
      simp [cf]
    rcases List.append_eq_append_iff.mp e with ⟨t,st,eq'⟩ | ⟨t,ft,eq'⟩
    · cases t with
      | nil => simp at eq'
      | cons d t =>
        obtain ⟨rfl,eg⟩ := List.cons.inj eq'
        obtain ⟨b,l,c,r,i,j,k,h₁,h₂,mem,hl,hi,hc,hj⟩ := ir cx eg
        obtain ⟨ct,cf⟩ := lengths child
        refine ⟨b,a :: (u ++ l),c,r,v.reverse ++ a :: i,j,k,?_,?_,mem,?_,?_,hc,hj⟩
        · simp [h₁]
        · simp [h₂]
        · simp [st,hl,ct]
        simp [st,hi,cf,Nat.add_left_comm]
    cases t with
    | nil => simp at eq'
    | cons d t =>
      obtain ⟨rfl,ec⟩ := List.cons.inj eq'
      obtain ⟨y,r',yt,cy⟩ := matching (balanced f) ft
      change x ++ false :: q = t ++ false :: g.path at ec
      rw [yt,List.append_assoc,List.cons_append] at ec
      have ex := close_unique cx cy ec
      subst y
      rw [yt] at ft
      obtain ⟨b,l,c,r,i,j,k,h₁,h₂,mem,hl,hi,hc,hj⟩ := ih cx ft
      refine ⟨b,a :: l,c,r ++ w,i,j,k ++ a :: z.reverse,?_,?_,mem,?_,?_,hc,hj⟩
      · simp [h₁]
      · simp [h₂]
      · simp [hl]
      simp [hi]

theorem marked (t : Tracks f u v.reverse) {p x q : Word} (cx : Complete x)
    (eq : f.path = p ++ true :: (x ++ false :: q)) : Mark u v p x := by
  simpa only [List.reverse_reverse] using mark t cx eq

theorem root_at (l r : List A) (a : A) : (l ++ a :: r)[l.length]? = some a := by
  rw [List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem inside_at {l c r : List A} {i : ℕ} {a : A}
    (h : (l ++ (c ++ r))[i]? = some a) (lo : l.length ≤ i)
    (hi : i < l.length + c.length) : a ∈ c := by
  rw [List.getElem?_append_right lo,List.getElem?_append_left (by omega)] at h
  exact List.mem_of_getElem? h

theorem pre_pair {R : A → A → Prop} (t : Tracks f u v.reverse) (hv : v.Pairwise R)
    {i j : ℕ} {a b : A} (e : Encloses f.path i j)
    (ha : u[i]? = some a) (hb : u[j]? = some b) : R b a := by
  obtain ⟨p,x,q,eq,cx,rfl,lo,hi⟩ := e
  obtain ⟨y,l,c,r,d,w,s,rfl,rfl,mem,hl,_,hc,_⟩ := marked t cx eq
  rw [← hl,root_at] at ha
  cases Option.some.inj ha
  rw [← List.singleton_append,← List.append_assoc] at hb
  have bc := inside_at hb (by simp; omega) (by simp; omega)
  exact (List.pairwise_append.mp (List.pairwise_append.mp hv).2.1).2.2 b
    ((mem b).mp bc) _ (by simp)

theorem post_pair {R : A → A → Prop} (t : Tracks f u v.reverse) (hu : u.Pairwise R)
    {i j : ℕ} {a b : A} (e : Below f.path i j)
    (ha : v[i]? = some a) (hb : v[j]? = some b) : R b a := by
  obtain ⟨p,x,q,eq,cx,lo,hi,rfl⟩ := e
  obtain ⟨y,l,c,r,d,w,s,rfl,rfl,mem,_,hd,_,hw⟩ := marked t cx eq
  rw [← List.append_assoc,← hd,← hw,← List.length_append,root_at] at hb
  cases Option.some.inj hb
  have aw := inside_at ha (by omega) (by omega)
  exact (List.pairwise_cons.mp (List.pairwise_append.mp hu).2.1).1 a
    (List.mem_append.mpr (.inl ((mem a).mpr aw)))

end Walk
