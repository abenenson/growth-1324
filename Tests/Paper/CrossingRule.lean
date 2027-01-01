module

public import Growth1324.Statement

@[expose] public section

/-! # Cells and columns, the crossing rule

A column consists of the points (i, π(i)) of a permutation π. The points are named by their places i, from left to
right, and π(i) is the height of the point i. The set U holds the points of the upper cell, and all other points belong
to the lower cell V. -/

namespace PaperCells

/-! ## Plane forests with named vertices -/

/-- A plane forest whose vertices have names. It is empty, or it consists of the first root r, the child forest H of r
and the forest G of the later trees. -/
inductive Named (α : Type) where
  | empty : Named α
  | node (r : α) (H G : Named α) : Named α

namespace Named
variable {α : Type}

/-- Preorder: r, then H, then G. -/
def preorder : Named α → List α
  | empty => []
  | node r H G => r :: (preorder H ++ preorder G)

/-- Postorder: H, then r, then G. -/
def postorder : Named α → List α
  | empty => []
  | node r H G => postorder H ++ r :: postorder G

/-- The vertex x is a proper descendant of the vertex y. The proper descendants of a root are the vertices of its child
forest. -/
def Descendant (x y : α) : Named α → Prop
  | empty => False
  | node r H G => y = r ∧ x ∈ preorder H ∨ Descendant x y H ∨ Descendant x y G

theorem mem_postorder {x : α} (F : Named α) : x ∈ postorder F ↔ x ∈ preorder F := by
  induction F with
  | empty => exact Iff.rfl
  | node r H G ih ig =>
    simp only [postorder,preorder,List.mem_append,List.mem_cons,ih,ig]
    exact or_left_comm

theorem length_postorder (F : Named α) : (postorder F).length = (preorder F).length := by
  induction F with
  | empty => rfl
  | node r H G ih ig =>
    simp only [postorder,preorder,List.length_append,List.length_cons,ih,ig]
    omega

variable {R S : α → α → Prop}

theorem descendant_mem {x y : α} {F : Named α} (h : Descendant x y F) : x ∈ preorder F ∧ y ∈ preorder F := by
  induction F with
  | empty => exact h.elim
  | node r H G ih ig =>
    simp only [preorder,List.mem_cons,List.mem_append]
    rcases h with ⟨e,m⟩ | h | h
    · exact ⟨.inr (.inl m),.inl e⟩
    · exact ⟨.inr (.inl (ih h).1),.inr (.inl (ih h).2)⟩
    · exact ⟨.inr (.inr (ig h).1),.inr (.inr (ig h).2)⟩

/-- In a forest whose preorder increases for R and whose postorder increases for S, the vertex x is a proper descendant
of y if and only if y comes before x in preorder and after x in postorder. -/
theorem descendant_iff (asymm : ∀ a b, R a b → ¬ R b a) (asymm' : ∀ a b, S a b → ¬ S b a) {x y : α} {F : Named α}
    (pre : (preorder F).Pairwise R) (post : (postorder F).Pairwise S) :
    Descendant x y F ↔ x ∈ preorder F ∧ y ∈ preorder F ∧ R y x ∧ S x y := by
  induction F with
  | empty => exact ⟨False.elim,fun h ↦ (List.not_mem_nil h.1).elim⟩
  | node r H G ih ig =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp pre
    obtain ⟨preH,preG,cross⟩ := List.pairwise_append.mp tail
    obtain ⟨postH,back,cross'⟩ := List.pairwise_append.mp post
    obtain ⟨last,postG⟩ := List.pairwise_cons.mp back
    have rh (z : α) (m : z ∈ preorder H) : R r z := first z (List.mem_append_left _ m)
    have rg (z : α) (m : z ∈ preorder G) : R r z := first z (List.mem_append_right _ m)
    have hr (z : α) (m : z ∈ preorder H) : S z r := cross' z ((mem_postorder H).mpr m) r List.mem_cons_self
    have gr (z : α) (m : z ∈ preorder G) : S r z := last z ((mem_postorder G).mpr m)
    have hg (z : α) (m : z ∈ preorder H) (w : α) (k : w ∈ preorder G) : S z w :=
      cross' z ((mem_postorder H).mpr m) w (List.mem_cons_of_mem _ ((mem_postorder G).mpr k))
    have ih := ih preH postH
    have ig := ig preG postG
    simp only [Descendant,preorder,List.mem_cons,List.mem_append,ih,ig]
    constructor
    · rintro (⟨rfl,m⟩ | ⟨mx,my,a,b⟩ | ⟨mx,my,a,b⟩)
      · exact ⟨.inr (.inl m),.inl rfl,rh x m,hr x m⟩
      · exact ⟨.inr (.inl mx),.inr (.inl my),a,b⟩
      · exact ⟨.inr (.inr mx),.inr (.inr my),a,b⟩
    · rintro ⟨mx,my,a,b⟩
      rcases my with rfl | my | my
      · rcases mx with rfl | mx | mx
        · exact (asymm _ _ a a).elim
        · exact .inl ⟨rfl,mx⟩
        · exact (asymm' _ _ b (gr x mx)).elim
      · rcases mx with rfl | mx | mx
        · exact (asymm _ _ a (rh y my)).elim
        · exact .inr (.inl ⟨mx,my,a,b⟩)
        · exact (asymm' _ _ b (hg y my x mx)).elim
      · rcases mx with rfl | mx | mx
        · exact (asymm _ _ a (rg y my)).elim
        · exact (asymm _ _ a (cross x mx y my)).elim
        · exact .inr (.inr ⟨mx,my,a,b⟩)

theorem cut_unique {a b c d : List α} {r : α} (h : a ++ r :: b = c ++ r :: d) (ha : r ∉ a) (hc : r ∉ c) :
    a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl,(List.cons.inj h).2⟩
    | cons y c => exact (hc ((List.cons.inj h).1 ▸ List.mem_cons_self)).elim
  | cons x a ih =>
    cases c with
    | nil => exact (ha ((List.cons.inj h).1 ▸ List.mem_cons_self)).elim
    | cons y c =>
      obtain ⟨e,t⟩ := List.cons.inj h
      obtain ⟨p,q⟩ := ih t (fun m ↦ ha (List.mem_cons_of_mem _ m)) fun m ↦ hc (List.mem_cons_of_mem _ m)
      exact ⟨by rw [e,p],q⟩

/-- The two orders determine a forest with different names. -/
theorem orders_injective {F G : Named α} (nodup : (preorder F).Nodup) (pre : preorder F = preorder G)
    (post : postorder F = postorder G) : F = G := by
  induction F generalizing G with
  | empty =>
    cases G with
    | empty => rfl
    | node r H G => cases pre
  | node r H K ih ik =>
    cases G with
    | empty => cases pre
    | node s H' K' =>
      obtain ⟨rfl,tail⟩ := List.cons.inj pre
      obtain ⟨no,nd⟩ := List.nodup_cons.mp nodup
      have no' := no
      rw [show preorder H ++ preorder K = preorder H' ++ preorder K' from tail] at no'
      obtain ⟨h,k⟩ := cut_unique (show postorder H ++ r :: postorder K = postorder H' ++ r :: postorder K' from post)
        (fun m ↦ no (List.mem_append_left _ ((mem_postorder H).mp m)))
        fun m ↦ no' (List.mem_append_left _ ((mem_postorder H').mp m))
      have len : (preorder H).length = (preorder H').length := by
        rw [← length_postorder,← length_postorder,h]
      obtain ⟨p,q⟩ := List.append_inj tail len
      rw [ih nd.of_append_left p h,ik nd.of_append_right q k]

/-- A list splits into the entries with P and the entries without P, if no entry with P comes after one without P. -/
theorem split_list {P : α → Prop} [DecidablePred P] {l : List α} (h : l.Pairwise fun a b ↦ ¬ (¬ P a ∧ P b)) :
    l = l.filter (fun a ↦ P a) ++ l.filter fun a ↦ ¬ P a := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp h
    have ih := ih tail
    by_cases p : P a
    · rw [List.filter_cons_of_pos (by simpa using p),List.filter_cons_of_neg (by simpa using p),
        List.cons_append,← ih]
    · have none : l.filter (fun a ↦ P a) = [] :=
        List.filter_eq_nil_iff.mpr fun b m ↦ by simpa using fun q ↦ first b m ⟨p,q⟩
      rw [none,List.nil_append] at ih
      rw [List.filter_cons_of_neg (by simpa using p),none,List.nil_append,
        List.filter_cons_of_pos (by simpa using p),← ih]

/-- A list that increases for R is the preorder of a forest whose postorder increases for S, if no three entries p, i, j
follow each other in the list so that i comes after p for S and j before p. -/
theorem exists_forest (trans : ∀ a b c, S a b → S b c → S a c) (total : ∀ a b, a ≠ b → S a b ∨ S b a)
    (asymm : ∀ a b, R a b → ¬ R b a) (l : List α) (sorted : l.Pairwise R)
    (free : ∀ p ∈ l, ∀ i ∈ l, ∀ j ∈ l, R p i → R i j → S p i → S j p → False) :
    ∃ F : Named α, preorder F = l ∧ (postorder F).Pairwise S := by
  classical
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => exact ⟨empty,rfl,List.Pairwise.nil⟩
    | cons p l =>
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
      have cut := split_list (P := fun j ↦ S j p) (l := l) (tail.imp_of_mem fun {i j} mi mj r bad ↦ by
        have ne : p ≠ i := fun e ↦ asymm _ _ (first i mi) (e ▸ first i mi)
        exact free p List.mem_cons_self i (List.mem_cons_of_mem _ mi) j (List.mem_cons_of_mem _ mj) (first i mi) r
          ((total p i ne).resolve_right bad.1) bad.2)
      have part (Q : α → Bool) : ∃ F : Named α, preorder F = l.filter Q ∧ (postorder F).Pairwise S := by
        refine ih _ (hn ▸ Nat.lt_succ_of_le (List.length_filter_le _ _)) (l.filter Q) (tail.filter _) ?_ rfl
        intro a ma b mb c mc
        exact free a (List.mem_cons_of_mem _ (List.mem_filter.mp ma).1) b (List.mem_cons_of_mem _ (List.mem_filter.mp mb).1)
          c (List.mem_cons_of_mem _ (List.mem_filter.mp mc).1)
      obtain ⟨H,preH,postH⟩ := part fun j ↦ S j p
      obtain ⟨G,preG,postG⟩ := part fun j ↦ ¬ S j p
      have hp (z : α) (m : z ∈ postorder H) : S z p := by
        rw [mem_postorder,preH] at m
        simpa using (List.mem_filter.mp m).2
      have pg (z : α) (m : z ∈ postorder G) : S p z := by
        rw [mem_postorder,preG] at m
        obtain ⟨m,no⟩ := List.mem_filter.mp m
        have ne : p ≠ z := fun e ↦ asymm _ _ (first z m) (e ▸ first z m)
        exact (total p z ne).resolve_right (by simpa using no)
      refine ⟨node p H G,?_,?_⟩
      · rw [preorder,preH,preG,← cut]
      · refine List.pairwise_append.mpr ⟨postH,List.pairwise_cons.mpr ⟨pg,postG⟩,fun a ma b mb ↦ ?_⟩
        rcases List.mem_cons.mp mb with rfl | mb
        · exact hp a ma
        · exact trans _ _ _ (hp a ma) (pg b mb)

end Named

/-! ## The forests of the two cells -/

open Named

variable {n : ℕ}

/-- F is the forest of the upper cell: its vertices are the points of U, read in preorder from left to right and in
postorder from top to bottom. -/
structure UpperForest (π : Equiv.Perm (Fin n)) (U : Fin n → Prop) (F : Named (Fin n)) : Prop where
  points : ∀ i, i ∈ preorder F ↔ U i
  leftRight : (preorder F).Pairwise fun i j ↦ i < j
  topBottom : (postorder F).Pairwise fun i j ↦ π j < π i

/-- G is the forest of the lower cell: its vertices are the points outside U, read in postorder from left to right and
in preorder from top to bottom. -/
structure LowerForest (π : Equiv.Perm (Fin n)) (U : Fin n → Prop) (G : Named (Fin n)) : Prop where
  points : ∀ i, i ∈ postorder G ↔ ¬ U i
  leftRight : (postorder G).Pairwise fun i j ↦ i < j
  topBottom : (preorder G).Pairwise fun i j ↦ π j < π i

/-- The crossing rule. Every point of the upper cell U lies above every point of the lower cell V. The points of U avoid
213 and those of V avoid 132. Then each of the two cells has exactly one forest, F and G. The column contains 1324 if
and only if, from left to right, it contains points v, u, v', u' with v and v' in V and with u and u' in U, such that v
is a proper descendant of v' and u' is a proper descendant of u. -/
theorem lemma_crossing (π : Equiv.Perm (Fin n)) (U : Fin n → Prop)
    (above : ∀ u v, U u → ¬ U v → π v < π u)
    (no213 : ∀ i j k, U i → U j → U k → i < j → j < k → ¬ (π j < π i ∧ π i < π k))
    (no132 : ∀ i j k, ¬ U i → ¬ U j → ¬ U k → i < j → j < k → ¬ (π i < π k ∧ π k < π j)) :
    (∃! F, UpperForest π U F) ∧ (∃! G, LowerForest π U G) ∧
    ∀ F G, UpperForest π U F → LowerForest π U G →
      (¬ Growth1324.Avoids π ↔ ∃ v u v' u', v < u ∧ u < v' ∧ v' < u' ∧ ¬ U v ∧ ¬ U v' ∧ U u ∧ U u' ∧
        Descendant v v' G ∧ Descendant u' u F) := by
  classical
  have down_trans (a b c : Fin n) (x : π b < π a) (y : π c < π b) : π c < π a := y.trans x
  have down_total (a b : Fin n) (ne : a ≠ b) : π b < π a ∨ π a < π b :=
    (lt_or_gt_of_ne fun e ↦ ne (π.injective e)).symm
  have order : (List.finRange n).Pairwise (· < ·) := (List.sortedLT_finRange n).pairwise
  have heights : ((List.finRange n).map π.symm).reverse.Pairwise fun i j ↦ π j < π i := by
    rw [List.pairwise_reverse,List.pairwise_map]
    simpa only [Equiv.apply_symm_apply] using order
  have all (i : Fin n) : i ∈ ((List.finRange n).map π.symm).reverse :=
    List.mem_reverse.mpr (List.mem_map.mpr ⟨π i,List.mem_finRange _,π.symm_apply_apply i⟩)
  have nd {R : Fin n → Fin n → Prop} (asymm : ∀ a b, R a b → ¬ R b a) {l : List (Fin n)} (h : l.Pairwise R) :
      l.Nodup := by
    refine List.Pairwise.imp (fun {a b} r (e : a = b) ↦ ?_) h
    subst e
    exact asymm a a r r
  have same {R : Fin n → Fin n → Prop} (asymm : ∀ a b, R a b → ¬ R b a) {l k : List (Fin n)} (hl : l.Pairwise R)
      (hk : k.Pairwise R) (mem : ∀ i, i ∈ l ↔ i ∈ k) : l = k := by
    exact List.Perm.eq_of_pairwise (fun a b _ _ x y ↦ (asymm a b x y).elim) hl hk
      ((List.perm_ext_iff_of_nodup (nd asymm hl) (nd asymm hk)).mpr mem)
  have right_asymm (a b : Fin n) (h : a < b) : ¬ b < a := lt_asymm h
  have down_asymm (a b : Fin n) (h : π b < π a) : ¬ π a < π b := lt_asymm h
  refine ⟨?_,?_,fun F G hF hG ↦ ?_⟩
  · obtain ⟨F,pre,post⟩ := exists_forest (R := fun i j : Fin n ↦ i < j) (S := fun i j ↦ π j < π i) down_trans down_total
      right_asymm ((List.finRange n).filter fun i ↦ U i) (order.filter _) (by
        intro p mp i mi j mj pi ij x y
        exact no213 p i j (by simpa using mp) (by simpa using mi) (by simpa using mj) pi ij ⟨x,y⟩)
    have points (i : Fin n) : i ∈ preorder F ↔ U i := by simp [pre]
    refine ⟨F,⟨points,pre ▸ order.filter _,post⟩,fun F' h ↦ ?_⟩
    have left : (preorder F).Pairwise fun i j ↦ i < j := pre ▸ order.filter _
    exact orders_injective (nd right_asymm h.leftRight)
      (same right_asymm h.leftRight left fun i ↦ (h.points i).trans (points i).symm)
      (same down_asymm h.topBottom post fun i ↦ by rw [mem_postorder,mem_postorder,h.points,points])
  · obtain ⟨G,pre,post⟩ := exists_forest (R := fun i j ↦ π j < π i) (S := fun i j : Fin n ↦ i < j)
      (fun _ _ _ ↦ lt_trans) (fun _ _ ↦ lt_or_gt_of_ne) down_asymm
      (((List.finRange n).map π.symm).reverse.filter fun i ↦ ¬ U i) (heights.filter _) (by
        intro p mp i mi j mj pi ij x y
        exact no132 j p i (by simpa using (List.mem_filter.mp mj).2) (by simpa using (List.mem_filter.mp mp).2)
          (by simpa using (List.mem_filter.mp mi).2) y x ⟨ij,pi⟩)
    have points (i : Fin n) : i ∈ preorder G ↔ ¬ U i := by
      rw [pre,List.mem_filter]
      exact ⟨fun h ↦ by simpa using h.2,fun h ↦ ⟨all i,by simpa using h⟩⟩
    refine ⟨G,⟨fun i ↦ (mem_postorder G).trans (points i),post,pre ▸ heights.filter _⟩,fun G' h ↦ ?_⟩
    have down : (preorder G).Pairwise fun i j ↦ π j < π i := pre ▸ heights.filter _
    have points' (i : Fin n) : i ∈ preorder G' ↔ ¬ U i := (mem_postorder G').symm.trans (h.points i)
    exact orders_injective (nd down_asymm h.topBottom)
      (same down_asymm h.topBottom down fun i ↦ (points' i).trans (points i).symm)
      (same right_asymm h.leftRight post fun i ↦ by rw [mem_postorder,mem_postorder,points',points])
  have descF (x y : Fin n) : Descendant x y F ↔ U x ∧ U y ∧ y < x ∧ π y < π x := by
    rw [descendant_iff right_asymm down_asymm hF.leftRight hF.topBottom,hF.points,hF.points]
  have descG (x y : Fin n) : Descendant x y G ↔ ¬ U x ∧ ¬ U y ∧ π x < π y ∧ x < y := by
    rw [descendant_iff down_asymm right_asymm hG.topBottom hG.leftRight,← mem_postorder,← mem_postorder,hG.points,
      hG.points]
  rw [Growth1324.Avoids,not_not]
  constructor
  · rintro ⟨a,b,c,d,ab,bc,cd,ac,cb,bd⟩
    have up {i j : Fin n} (hi : U i) (lt : π i < π j) : U j := by
      by_contra no
      exact lt_asymm lt (above i j hi no)
    have hc : ¬ U c := fun hc ↦ no213 b c d (up hc cb) hc (up hc (cb.trans bd)) bc cd ⟨cb,bd⟩
    have ha : ¬ U a := fun ha ↦ hc (up ha ac)
    have hb : U b := by
      by_contra hb
      exact no132 a b c ha hb hc ab bc ⟨ac,cb⟩
    have hd := up hb bd
    exact ⟨a,b,c,d,ab,bc,cd,ha,hc,hb,hd,(descG a c).mpr ⟨ha,hc,ac,ab.trans bc⟩,
      (descF d b).mpr ⟨hd,hb,bc.trans cd,bd⟩⟩
  · rintro ⟨v,u,v',u',vu,uv,vu',hv,hv',hu,hu',dv,du⟩
    exact ⟨v,u,v',u',vu,uv,vu',((descG v v').mp dv).2.2.1,above u v' hu hv',((descF u' u).mp du).2.2.2⟩

end PaperCells

/-- info: 'PaperCells.lemma_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperCells.lemma_crossing
