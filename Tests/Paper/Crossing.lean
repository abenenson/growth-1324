import Mathlib.Data.List.FinRange
import Growth1324.Shared.Traversal
import Growth1324.Upper.Interleavings.ReadingOrder
import Growth1324.Upper.Layers.MaskRecovery

/-! # Section 2.3, Lemma 3, the crossing rule for a single column -/

namespace Tests.Paper

open StanleyWilf SourceOrder

section
variable {A B : Type} [LinearOrder B] {f : Forest} {u v : List A}

/-- A pair increasing in both tracks marks a root and a vertex of its child
forest. Record the child block in preorder and in postorder. -/
private theorem nested_pair (X Y : A → B) (a b : A) (t : Tracks f u v)
    (ox : u.Pairwise (fun i j => X i < X j))
    (oy : v.Pairwise (fun i j => Y i < Y j))
    (ha : a ∈ u) (hb : b ∈ u) (ab : X a < X b) (rise : Y a < Y b) :
    ∃ (p x q : List Bool) (l c r d e s : List A),
      f.path = p ++ true :: (x ++ false :: q) ∧ Frames.Complete x ∧
      u = l ++ a :: (c ++ r) ∧ v.reverse = d ++ (e ++ a :: s) ∧
      b ∈ c ∧ b ∈ e ∧ l.length = p.count true ∧ d.length = p.count false ∧
      c.length = x.count true ∧ e.length = x.count false := by
  induction t with
  | nil => simp at ha
  | @node f g u v w z y child rest ih ir =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ox
    obtain ⟨ou,ow,uw⟩ := List.pairwise_append.mp tail
    obtain ⟨oz,ov',zv⟩ := List.pairwise_append.mp oy
    have ov := (List.pairwise_cons.mp ov').2
    have rest_first (i : A) (hi : i ∈ w) (j : A) (hj : j ∈ y :: u) : Y i < Y j := by
      apply zv i (rest.perm.mem_iff.mp hi) j
      simpa only [List.mem_cons,child.perm.mem_iff] using hj
    have in_tail : b ∈ u ++ w := by
      rcases List.mem_cons.mp hb with h | h
      · subst y
        rcases List.mem_cons.mp ha with h | h
        · exact (ab.ne (congrArg X h)).elim
        exact (lt_asymm ab (first a h)).elim
      exact h
    rcases List.mem_cons.mp ha with h | h
    · subst y
      rcases List.mem_append.mp in_tail with h | h
      · obtain ⟨ct,cf⟩ := Walk.lengths child
        exact ⟨[],f.path,g.path,[],u,w,[],v.reverse,z.reverse,rfl,
          Placement.balanced f,rfl,by simp,h,List.mem_reverse.mpr (child.perm.mem_iff.mp h),
          rfl,rfl,ct.symm,by simp [cf]⟩
      exact (lt_asymm rise (rest_first b h a (by simp))).elim
    rcases List.mem_append.mp h with au | aw
    · rcases List.mem_append.mp in_tail with bu | bw
      · obtain ⟨p,x,q,l,c,r,d,e,s,path,full,pre,post,bc,be,hl,hd,hc,he⟩ := ih ou ov au bu
        refine ⟨true :: p,x,q ++ false :: g.path,y :: l,c,r ++ w,d,e,s ++ y :: z.reverse,
          ?_,full,?_,?_,bc,be,?_,?_,hc,he⟩
        · simp [Forest.path,path]
        · simp [pre]
        · simp [post]
        · simp [hl]
        simp [hd]
      exact (lt_asymm rise (rest_first b bw a (List.mem_cons.mpr (.inr au)))).elim
    rcases List.mem_append.mp in_tail with bu | bw
    · exact (lt_asymm ab (uw b bu a aw)).elim
    obtain ⟨p,x,q,l,c,r,d,e,s,path,full,pre,post,bc,be,hl,hd,hc,he⟩ := ir ow oz aw bw
    obtain ⟨ct,cf⟩ := Walk.lengths child
    refine ⟨true :: (f.path ++ false :: p),x,q,y :: (u ++ l),c,r,
      v.reverse ++ y :: d,e,s,?_,full,?_,?_,bc,be,?_,?_,hc,he⟩
    · simp [Forest.path,path]
    · simp [pre]
    · simp [post]
    · simp [hl,ct]
    simp [hd,cf]

private theorem same_index {X : A → B} {a : A} {i j : ℕ}
    (o : u.Pairwise (fun x y => X x < X y))
    (hi : u[i]? = some a) (hj : u[j]? = some a) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (lt_irrefl (X a) (Walk.compare_at o hi hj h)).elim
  · exact h
  exact (lt_irrefl (X a) (Walk.compare_at o hj hi h)).elim

private theorem block_index {X : A → B} {a : A} {i : ℕ} (l c r : List A)
    (o : (l ++ (c ++ r)).Pairwise (fun x y => X x < X y))
    (hi : (l ++ (c ++ r))[i]? = some a) (h : a ∈ c) :
    l.length ≤ i ∧ i < l.length + c.length := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem h
  have hit : (l ++ ((s ++ a :: t) ++ r))[(l ++ s).length]? = some a := by
    simpa only [List.append_assoc,List.cons_append] using Walk.root_at (l ++ s) (t ++ r) a
  have eq := same_index (X := X) o hi hit
  simp only [eq,List.length_append,List.length_cons]
  omega

private theorem pre_rise (X Y : A → B) (t : Tracks f u v)
    (ox : u.Pairwise (fun i j => X i < X j))
    (oy : v.Pairwise (fun i j => Y i < Y j))
    {i j : ℕ} {a b : A} (ha : u[i]? = some a) (hb : u[j]? = some b)
    (ab : X a < X b) (rise : Y a < Y b) : Encloses f.path i j := by
  obtain ⟨p,x,q,l,c,r,_,_,_,path,full,pre,_,bc,_,hl,_,hc,_⟩ :=
    nested_pair X Y a b t ox oy (List.mem_of_getElem? ha) (List.mem_of_getElem? hb) ab rise
  rw [pre] at ox ha hb
  have root := same_index (X := X) ox ha (Walk.root_at l (c ++ r) a)
  have mid := block_index (X := X) (i := j) (a := b) (l ++ [a]) c r
    (by simpa only [List.append_assoc,List.singleton_append] using ox)
    (by simpa only [List.append_assoc,List.singleton_append] using hb) bc
  simp only [List.length_append,List.length_cons,List.length_nil] at mid
  exact ⟨p,x,q,path,full,root.trans hl,by omega,by omega⟩

private theorem post_rise (X Y : A → B) (t : Tracks f u v.reverse)
    (ox : u.Pairwise (fun i j => X i < X j))
    (oy : v.Pairwise (fun i j => Y j < Y i))
    {i j : ℕ} {a b : A} (ha : v[i]? = some a) (hb : v[j]? = some b)
    (ab : X b < X a) (rise : Y b < Y a) : Crossing.Below f.path i j := by
  have mem (z : A) (hz : z ∈ v) : z ∈ u := t.perm.mem_iff.mpr (List.mem_reverse.mpr hz)
  obtain ⟨p,x,q,_,_,_,d,e,s,path,full,_,post,_,ae,_,hd,_,he⟩ :=
    nested_pair X Y b a t ox (List.pairwise_reverse.mpr oy)
      (mem b (List.mem_of_getElem? hb)) (mem a (List.mem_of_getElem? ha)) ab rise
  rw [List.reverse_reverse] at post
  rw [post] at oy ha hb
  have mid := block_index (B := Bᵒᵈ) (X := Y) d e (b :: s) oy ha ae
  rw [← List.append_assoc] at oy hb
  have root := same_index (B := Bᵒᵈ) (X := Y) oy hb (Walk.root_at (d ++ e) s b)
  rw [List.length_append] at root
  exact ⟨p,x,q,path,full,by omega,by omega,by omega⟩

end

section
variable {n : ℕ} {xs ys : List (Fin n)} {F G : Forest}

private theorem tail_mem {p q : List (Fin n)} {a b : Fin n}
    (o : (p ++ a :: q).Pairwise (· < ·)) (h : b ∈ p ++ a :: q) (lt : a < b) :
    b ∈ q := by
  rcases List.mem_append.mp h with h | h
  · exact (lt_asymm lt ((List.pairwise_append.mp o).2.2 b h a (by simp))).elim
  rcases List.mem_cons.mp h with h | h
  · exact (lt.ne h.symm).elim
  exact h

private theorem cut_four {a b c d : Fin n}
    (ab : a < b) (bc : b < c) (cd : c < d) :
    ∃ p l k r q, List.finRange n = p ++ a :: (l ++ b :: (k ++ c :: (r ++ d :: q))) := by
  obtain ⟨p,s,ep⟩ := List.append_of_mem (show a ∈ List.finRange n by simp)
  have op := (List.sortedLT_finRange n).pairwise
  rw [ep] at op
  have afterA (i : Fin n) (lt : a < i) : i ∈ s :=
    tail_mem op (by rw [← ep]; simp) lt
  obtain ⟨l,t,el⟩ := List.append_of_mem (afterA b ab)
  have ol := (List.pairwise_cons.mp (List.pairwise_append.mp op).2.1).2
  rw [el] at ol
  have afterB (i : Fin n) (lt : b < i) : i ∈ t :=
    tail_mem ol (by rw [← el]; exact afterA i (ab.trans lt)) lt
  obtain ⟨k,u,ek⟩ := List.append_of_mem (afterB c bc)
  have ok := (List.pairwise_cons.mp (List.pairwise_append.mp ol).2.1).2
  rw [ek] at ok
  obtain ⟨r,q,er⟩ := List.append_of_mem
    (tail_mem ok (by rw [← ek]; exact afterB d (bc.trans cd)) cd)
  exact ⟨p,l,k,r,q,by rw [ep,el,ek,er]⟩

/-- The rank in a cell is the number of earlier letters of its color. -/
private theorem at_letter (m : Fin n → Bool) (l r : List (Fin n)) (a : Fin n)
    (eq : xs = l ++ a :: r) {b : Bool} (h : m a = b) :
    (if b then xs.filter m else xs.filter (fun i => !(m i)))[(l.map m).count b]? = some a := by
  obtain ⟨i,hi,hit⟩ := Walk.pick (Walk.paint_weave xs m) (l.map m) b (r.map m)
    (by rw [eq,List.map_append,List.map_cons,h])
  rw [eq,List.length_map,Walk.root_at] at hi
  exact hit.trans hi.symm

private theorem crossing_of_rises (π : Equiv.Perm (Fin n)) (m : Fin n → Bool)
    (oy : ys.Pairwise (fun i j => π i < π j))
    (tf : Tracks F ((List.finRange n).filter m) (ys.filter m))
    (tg : Tracks G (ys.filter (fun i => !(m i))).reverse
      ((List.finRange n).filter (fun i => !(m i))).reverse)
    {a b c d : Fin n} (ab : a < b) (bc : b < c) (cd : c < d)
    (ma : m a = false) (mb : m b = true) (mc : m c = false) (md : m d = true)
    (ac : π a < π c) (bd : π b < π d) :
    Four F.path G.path ((List.finRange n).map m) := by
  obtain ⟨p,l,k,r,q,eq⟩ := cut_four ab bc cd
  let h := p ++ a :: l
  let i := h ++ b :: k
  let o := i ++ c :: r
  have ja := at_letter m p _ a eq ma
  have ub := at_letter (xs := List.finRange n) m h (k ++ c :: (r ++ d :: q)) b
    (by simp [eq,h]) mb
  have jc := at_letter (xs := List.finRange n) m i (r ++ d :: q) c (by simp [eq,i,h]) mc
  have ud := at_letter (xs := List.finRange n) m o q d (by simp [eq,o,i,h]) md
  have ik : (i.map m).count false = (h.map m).count false + (k.map m).count false := by
    simp [i,mb]
  have ok : (o.map m).count true =
      (h.map m).count true + 1 + (k.map m).count true + (r.map m).count true := by
    simp [o,i,mb,mc]
    omega
  rw [ik] at jc
  rw [ok] at ud
  have ox := (List.sortedLT_finRange n).pairwise
  have down := post_rise (A := Fin n) (B := (Fin n)ᵒᵈ) π (fun x => x) tg
    (List.pairwise_reverse.mpr (oy.filter _)) (ox.filter _) ja jc ac (ab.trans bc)
  have up := pre_rise (A := Fin n) (B := Fin n) (fun x => x) π tf
    (ox.filter _) (oy.filter _) ub ud (bc.trans cd) bd
  refine ⟨p.map m,l.map m,k.map m,r.map m,q.map m,?_,?_,?_⟩
  · simp [eq,ma,mb,mc,md]
  · simpa only [h,List.map_append,List.map_cons,ma] using down
  simpa only [h,List.map_append,List.map_cons,ma] using up

private theorem contains_of_crossing (π : Equiv.Perm (Fin n)) (m : Fin n → Bool)
    (sep : ∀ u v, m u = true → m v = false → π v < π u)
    (ox : xs.Pairwise (· < ·)) (oy : ys.Pairwise (fun i j => π i < π j))
    (tf : Tracks F (xs.filter m) (ys.filter m))
    (tg : Tracks G (ys.filter (fun i => !(m i))).reverse (xs.filter (fun i => !(m i))).reverse)
    (four : Four F.path G.path (xs.map m)) :
    ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ π a < π c ∧ π c < π b ∧ π b < π d := by
  obtain ⟨p,l,k,r,q,eq,down,up⟩ := four
  let h := p ++ false :: l
  let i := h ++ true :: k
  let o := i ++ false :: r
  have weave := Walk.paint_weave xs m
  obtain ⟨a,xa,ja⟩ := Walk.pick weave p false _ eq
  obtain ⟨b,xb,ub⟩ := Walk.pick weave h true (k ++ false :: (r ++ true :: q)) (by simp [h,eq])
  obtain ⟨c,xc,jc⟩ := Walk.pick weave i false (r ++ true :: q) (by simp [i,h,eq])
  obtain ⟨d,xd,ud⟩ := Walk.pick weave o true q (by simp [o,i,h,eq])
  have ik : i.count false = h.count false + k.count false := by simp [i]
  have ok : o.count true = h.count true + 1 + k.count true + r.count true := by
    simp [o,i]
    omega
  rw [ik] at jc
  rw [ok] at ud
  have bu : b ∈ xs.filter m := List.mem_of_getElem? ub
  have cv : c ∈ xs.filter (fun z => !(m z)) := List.mem_of_getElem? jc
  have vb : m b = true := (List.mem_filter.mp bu).2
  have vc : m c = false := by simpa using (List.mem_filter.mp cv).2
  have tf' : Tracks F (xs.filter m) (ys.filter m).reverse.reverse := by simpa using tf
  have orderU : (ys.filter m).reverse.Pairwise (fun x y => π y < π x) :=
    List.pairwise_reverse.mpr (oy.filter _)
  have orderV : (ys.filter (fun z => !(m z))).reverse.Pairwise (fun x y => π y < π x) :=
    List.pairwise_reverse.mpr (oy.filter _)
  exact ⟨a,b,c,d,Walk.compare_at ox xa xb (by simp [h]),
    Walk.compare_at ox xb xc (by simp [i]),Walk.compare_at ox xc xd (by simp [o]),
    Walk.post_pair tg orderV down ja jc,sep b c vb vc,Walk.pre_pair tf' orderU up ub ud⟩

end

/-- A separated column with a 213-avoiding upper cell and a 132-avoiding
lower cell contains 1324 exactly when its two forests cross. -/
theorem column_contains_iff_crossing :
    ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (upper : Fin n → Bool),
      (∀ u v : Fin n, upper u = true → upper v = false → π v < π u) →
      (∀ i j k : Fin n, i < j → j < k →
        upper i = true → upper j = true → upper k = true →
        π j < π i → π i < π k → False) →
      (∀ i j k : Fin n, i < j → j < k →
        upper i = false → upper j = false → upper k = false →
        π i < π k → π k < π j → False) →
      ((∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧
          π i < π k ∧ π k < π j ∧ π j < π l) ↔
        (let xs := List.finRange n
         let ys := xs.map π.symm
         let lower : Fin n → Bool := fun i => !(upper i)
         ∃ F G : StanleyWilf.Forest,
           StanleyWilf.Tracks F (xs.filter upper) (ys.filter upper) ∧
           StanleyWilf.Tracks G (ys.filter lower).reverse (xs.filter lower).reverse ∧
           SourceOrder.Four F.path G.path (xs.map upper))) := by
  intro n π upper sep no213 no132
  let xs := List.finRange n
  let ys := xs.map π.symm
  let lower : Fin n → Bool := fun i => !(upper i)
  have ox : xs.Pairwise (· < ·) := (List.sortedLT_finRange n).pairwise
  have oy : ys.Pairwise (fun i j => π i < π j) := by
    simpa only [ys,List.pairwise_map,Equiv.apply_symm_apply] using ox
  constructor
  · rintro ⟨a,b,c,d,ab,bc,cd,ac,cb,bd⟩
    have up (i j) (hi : upper i = true) (lt : π i < π j) : upper j = true := by
      cases h : upper j with
      | false => exact (lt_asymm lt (sep i j hi h)).elim
      | true => rfl
    have down (i j) (hj : upper j = false) (lt : π i < π j) : upper i = false := by
      cases h : upper i with
      | false => rfl
      | true => exact (lt_asymm lt (sep i j h hj)).elim
    have mc : upper c = false := by
      cases h : upper c with
      | false => rfl
      | true => exact (no213 b c d bc cd (up c b h cb) h (up c d h (cb.trans bd)) cb bd).elim
    have ma := down a c mc ac
    have mb : upper b = true := by
      cases h : upper b with
      | false => exact (no132 a b c ab bc ma h mc ac cb).elim
      | true => rfl
    have md := up b d mb bd
    have perm (m : Fin n → Bool) : (xs.filter m).Perm (ys.filter m) :=
      ((Equiv.Perm.map_finRange_perm π.symm).filter m).symm
    obtain ⟨F,u,tu,ou⟩ := traversal π.injective (xs.filter upper) (ox.filter _) (by
      intro i hi j hj k hk ij jk
      exact no213 i j k ij jk (List.mem_filter.mp hi).2 (List.mem_filter.mp hj).2
        (List.mem_filter.mp hk).2)
    have eu := List.Perm.eq_of_pairwise (fun _ _ _ _ h k => (lt_asymm h k).elim)
      ou (oy.filter upper) (tu.perm.symm.trans (perm upper))
    have tf : Tracks F (xs.filter upper) (ys.filter upper) := eu ▸ tu
    have ol : (xs.filter lower).reverse.Pairwise (fun i j => j < i) :=
      List.pairwise_reverse.mpr (ox.filter _)
    obtain ⟨H,v,tv,ov⟩ := traversal (α := (Fin n)ᵒᵈ) (β := (Fin n)ᵒᵈ) (q := π)
      π.injective (xs.filter lower).reverse ol (by
        intro i hi j hj k hk ij jk ji ik
        have low (z : Fin n) (hz : z ∈ (xs.filter lower).reverse) : upper z = false := by
          simpa [lower] using (List.mem_filter.mp (List.mem_reverse.mp hz)).2
        exact no132 k j i jk ij (low k hk) (low j hj) (low i hi) ik ji)
    have pv : (xs.filter lower).reverse.Perm (ys.filter lower).reverse :=
      (List.reverse_perm _).trans ((perm lower).trans (List.reverse_perm _).symm)
    have ol' : (ys.filter lower).reverse.Pairwise (fun i j => π j < π i) :=
      List.pairwise_reverse.mpr (oy.filter _)
    have ev := List.Perm.eq_of_pairwise (fun _ _ _ _ h k => (lt_asymm h k).elim)
      (show v.Pairwise (fun i j => π j < π i) from ov) ol' (tv.perm.symm.trans pv)
    have tg : Tracks H.mirror (ys.filter lower).reverse (xs.filter lower).reverse :=
      ev ▸ tv.reflect
    exact ⟨F,H.mirror,tf,tg,crossing_of_rises π upper oy tf tg ab bc cd ma mb mc md ac bd⟩
  rintro ⟨F,G,tf,tg,four⟩
  exact contains_of_crossing π upper sep ox oy tf tg four

/-- info: 'Tests.Paper.column_contains_iff_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms column_contains_iff_crossing

end Tests.Paper
