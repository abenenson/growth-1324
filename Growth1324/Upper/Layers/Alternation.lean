import Growth1324.Upper.Layers.RowsAndColumns

open StanleyWilf RootCut OrderDual Placement
noncomputable section
namespace Walk

variable {n : ℕ} (p : Av n)

/-- The active coordinate is position on odd layers and reversed value on even layers. -/
def axis (b : Bool) (i : Fin n) := if b then i else (p.val i).rev

def Runs (b : Bool) (u : List (Fin n)) := u.Pairwise (fun i j => axis p b i < axis p b j)

theorem same_order {b} {u v : List (Fin n)} (a : Runs p b u) (c : Runs p b v)
    (e : ∀ i, i ∈ u ↔ i ∈ v) : u = v := by
  let r := fun i j => axis p b i < axis p b j
  let _ : Std.Antisymm r := ⟨fun _ _ x y => (lt_asymm x y).elim⟩
  let _ : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  exact List.Pairwise.eq_of_mem_iff (r := r) a c e

theorem members {A : Type} {f} {u v : List A} (t : Tracks f u v.reverse) (i : A) :
    i ∈ u ↔ i ∈ v := by
  simpa only [List.mem_reverse] using (t.perm.mem_iff (a := i))

/-- Select the next layer's forest using the extreme point of the current layer. -/
theorem anchored (b : Bool) (z j : List (Fin n)) (a : Fin n)
    (hz : Runs p (!b) z) (hj : Runs p b j) (same : ∀ i, i ∈ z ↔ i ∈ j)
    (earlier : ∀ i ∈ z, axis p b i < axis p b a)
    (later : ∀ i ∈ z, axis p (!b) a < axis p (!b) i) :
    ∃ g : Forest, Tracks g.mirror z j.reverse := by
  cases b with
  | false =>
    have o : z.Pairwise (· < ·) := hz
    obtain ⟨f,v,t,h⟩ := upper_tracks p z a (by
      intro i hi
      exact ⟨later i hi,Fin.rev_lt_rev.mp (earlier i hi)⟩) o
    have vs : Runs p false v := h.imp (fun h => Fin.rev_lt_rev.mpr h)
    have eq := same_order p vs hj (fun i => (members t i).symm.trans (same i))
    exact ⟨f,eq ▸ t⟩
  | true =>
    let val (i : Fin n) := toDual (p.val i)
    have o : (z.map val).Pairwise (· < ·) :=
      List.pairwise_map.mpr (List.Pairwise.imp (fun h => Fin.rev_lt_rev.mp h) hz)
    obtain ⟨f,v,t,h⟩ := lower_tracks p (z.map val) a (by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
      have hl : k < a := earlier k hk
      have hh : p.val k < p.val a := Fin.rev_lt_rev.mp (later k hk)
      simpa [position,val] using And.intro hl hh) o
    have e : (z.map val).map (position p) = z := by
      simp [List.map_map,Function.comp_def,position,val]
    rw [e] at t
    have eq := same_order p (b := true) h hj (fun i => (members t i).symm.trans (same i))
    exact ⟨f,eq ▸ t⟩

theorem paint_weave {A : Type} (r : List A) (d : A → Bool) :
    Weave (r.map d) (r.filter d) (r.filter fun i => !(d i)) r := by
  induction r with
  | nil => exact .nil
  | cons i r ih =>
    cases e : d i
    · simpa [e] using Weave.second i ih
    simpa [e] using Weave.first i ih

theorem true_count {A : Type} {u j m : List A} {w} (h : Weave w u j m) :
    w.count true = u.length := by
  induction h with
  | nil => rfl
  | first i _ ih => simp [ih]
  | second i _ ih => simp [ih]

theorem ordered_weave {A : Type} {f g : Forest} {u v z j m : List A} {w}
    (t : Tracks f.mirror u v.reverse) (a : Tracks g.mirror z j.reverse)
    (h : Weave w u j m) (e : w.getLast? = some true) : Ordered f g w := by
  refine ⟨(true_count h).trans (t.length 0).symm,?_,.inr e⟩
  rw [← (weave_len h).2,track_len a]
  have c := GapOrder.countCloses (tokens g)
  rw [decomposes,Charge.closes,Charge.reflected] at c
  exact c

/-- The prefix ends at the last current point. Its other entries are exactly the next layer. -/
theorem cut_order (b : Bool) (u r s : List (Fin n)) (pos : u ≠ [])
    (ord : Runs p b u) (out : Runs p b r)
    (points : ∀ i, i ∈ r ↔ i ∈ u ∨ i ∈ s)
    (dis : ∀ i ∈ u, i ∉ s) :
    ∃ a ∈ u, ∃ m j q w, r = m ++ q ∧ Weave w u j m ∧ w.getLast? = some true ∧
      Runs p b m ∧ Runs p b (j ++ q) ∧ (∀ i, i ∈ s ↔ i ∈ j ∨ i ∈ q) ∧
      (∀ i ∈ j, axis p b i < axis p b a) ∧
      (∀ i ∈ u, ∀ k ∈ q, axis p b i < axis p b k) := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil u pos
  obtain ⟨a,ha,maxa⟩ := u.toFinset.exists_max_image (axis p b) ⟨x,List.mem_toFinset.mpr hx⟩
  simp only [List.mem_toFinset] at ha maxa
  obtain ⟨l,q,eq⟩ := List.append_of_mem ((points a).mpr (.inl ha))
  let m := l ++ [a]
  have split : r = m ++ q := by simp [eq,m]
  rw [split] at out points
  obtain ⟨om,oq,cross⟩ := List.pairwise_append.mp out
  have am : a ∈ m := by simp [m]
  have nq (i) (hi : i ∈ u) : i ∉ q :=
    fun h => (maxa i hi).not_gt (cross _ am i h)
  have sub (i) (hi : i ∈ u) : i ∈ m :=
    (List.mem_append.mp ((points i).mpr (.inl hi))).resolve_right (nq i hi)
  let d := fun i => decide (i ∈ u)
  let j := m.filter fun i => !(d i)
  have takeU : m.filter d = u := by
    apply same_order p (om.filter d) ord
    intro i
    simp only [List.mem_filter,d,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨sub i h,h⟩⟩
  have takeJ (i) : i ∈ j ↔ i ∈ m ∧ i ∉ u := by simp [j,d]
  have weave := paint_weave m d
  rw [takeU] at weave
  refine ⟨a,ha,m,j,q,m.map d,split,weave,?_,om,?_,?_,?_,fun i hi => cross i (sub i hi)⟩
  · simp [m,d,ha]
  · exact List.pairwise_append.mpr ⟨om.filter _,oq,fun i hi => cross i ((takeJ i).mp hi).1⟩
  · intro i
    rw [takeJ]
    have h := points i
    rw [List.mem_append] at h
    have a' := dis i
    have b' := nq i
    tauto
  intro i hi
  obtain ⟨hm,hu⟩ := (takeJ i).mp hi
  have il : i ∈ l := (List.mem_append.mp hm).resolve_right (by
    intro e
    exact hu (List.mem_singleton.mp e ▸ ha))
  exact (List.pairwise_append.mp om).2.2 i il a (by simp)

def PairLaw := ∀ (b : Bool) (f g : Forest) (u v z j m : List (Fin n)) w,
    Tracks f.mirror u v.reverse → Tracks g.mirror z j.reverse →
    Runs p (!b) v → Runs p (!b) z → Runs p b m →
    (∀ i ∈ u, ∀ k ∈ j, axis p (!b) i < axis p (!b) k) →
    Weave w u j m → ¬ SourceOrder.Four f.mirror.path g.mirror.path w

theorem alternating (ind : Indecomposable ⟨n,p⟩) (law : PairLaw p)
    (b : Bool) (f : Forest) (u v r s : List (Fin n))
    (tr : Tracks f.mirror u v.reverse) (pos : u ≠ []) (ord : Runs p b u)
    (out : Runs p b r) (inc : Runs p (!b) (v ++ s))
    (points : ∀ i, i ∈ r ↔ i ∈ u ∨ i ∈ s)
    (past : ∀ i, i ∉ r → ∀ k ∈ s, i < k ∧ p.val k < p.val i) :
    ∃ l, Layout f l r (v ++ s) := by
  induction s using WellFounded.induction (measure (fun l : List (Fin n) => l.toFinset.card)).wf
      generalizing b f u v r with
  | h s ih =>
    by_cases empty : s = []
    · subst s
      have eq := same_order p out ord (by simpa using points)
      exact ⟨[],by rw [eq,List.append_nil,Layout]; exact tr⟩
    obtain ⟨ov,os,sep⟩ := List.pairwise_append.mp inc
    have above (i) (hi : i ∈ u) := sep i ((members tr i).mp hi)
    have dis (i) (hi : i ∈ u) : i ∉ s := fun h => lt_irrefl _ (above i hi i h)
    obtain ⟨a,ha,m,j,q,w,eq,we,last,om,ojq,remains,left,right⟩ :=
      cut_order p b u r s pos ord out points dis
    have sj (k) (hk : k ∈ j) := (remains k).mpr (.inl hk)
    have sq (k) (hk : k ∈ q) := (remains k).mpr (.inr hk)
    have far (i) (hi : i ∉ s) (k) (hk : k ∈ q) : i < k ∧ p.val k < p.val i := by
      by_cases e : i ∈ r
      · have hu := ((points i).mp e).resolve_right hi
        have e₁ := right i hu k hk
        have e₂ := above i hu k (sq k hk)
        cases b <;> simp [axis] at e₁ e₂ <;> exact ⟨by assumption,by assumption⟩
      exact past i e k (sq k hk)
    have nj : j ≠ [] := by
      intro h
      exact empty (exhaust p ind s ⟨a,dis a ha⟩ (fun i hi k hk =>
        far i hi k (((remains k).mp hk).resolve_left (by simp [h]))))
    let z := s.filter fun i => decide (i ∈ j)
    have oz : Runs p (!b) z := os.filter _
    have same (i) : i ∈ z ↔ i ∈ j := by
      simp only [z,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun h => ⟨sj i h,h⟩⟩
    obtain ⟨oj,_,separate⟩ := List.pairwise_append.mp ojq
    obtain ⟨g,t⟩ := anchored p b z j a oz oj same
      (fun i hi => left i ((same i).mp hi))
      (fun i hi => above a ha i (sj i ((same i).mp hi)))
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil j nj
    have small : q.toFinset.card < s.toFinset.card := by
      apply Finset.card_lt_card
      constructor
      · intro i hi
        exact List.mem_toFinset.mpr (sq i (List.mem_toFinset.mp hi))
      intro subset
      have xq := List.mem_toFinset.mp (subset (List.mem_toFinset.mpr (sj x hx)))
      exact lt_irrefl _ (separate x hx x xq)
    have nz : z ≠ [] := List.ne_nil_of_mem ((same x).mpr hx)
    obtain ⟨l,tail⟩ := ih q small (!b) g z j s t nz oz os (by simpa using ojq)
      (fun i => by rw [same,remains]) far
    let edge : Edge := ⟨f,g,w,ordered_weave tr t we last,
      law b f g u v z j m w tr t ov oz om (fun i hi k hk => above i hi k (sj k hk)) we⟩
    have costPos : 0 < vertices g := by rw [← track_len t]; exact List.length_pos_of_ne_nil nj
    exact ⟨edge::l,rfl,costPos,u,v,j,m,s,q,tr,we,eq,rfl,tail⟩

theorem start_layout (ind : Indecomposable ⟨n,p⟩) (law : PairLaw p) :
    ∃ l, Represents ⟨n,p⟩ l := by
  have hn : 0 < n := ind.1
  let a : Fin n := ⟨0,hn⟩
  let r := (List.finRange n).reverse.map p.val.symm
  have all (i : Fin n) : i ∈ r := List.mem_map.mpr ⟨p.val i,by simp, p.val.symm_apply_apply i⟩
  have o := (List.sortedLT_finRange n).pairwise
  have out : Runs p false r := by
    apply List.pairwise_map.mpr
    apply List.pairwise_reverse.mpr
    simpa [axis] using o
  obtain ⟨l,s,eq⟩ := List.append_of_mem (show a ∈ List.finRange n by simp)
  have nil : l = [] := by
    by_contra ne
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil l ne
    rw [eq] at o
    have h := (List.pairwise_append.mp o).2.2 i hi a (by simp)
    exact Nat.not_lt_zero _ h
  rw [nil,List.nil_append] at eq
  have inc : Runs p true ([a] ++ s) := by rw [eq] at o; exact o
  have both (i) : i ∈ r ↔ i ∈ [a] ∨ i ∈ s := by
    rw [← List.mem_append]
    change i ∈ r ↔ i ∈ a::s
    rw [← eq]
    simp [all i]
  obtain ⟨l,h⟩ := alternating p ind law false leaf [a] [a] r s (Tracks.node a .nil .nil)
    (by simp) (List.pairwise_singleton _ _) out inc both (fun i hi => (hi (all i)).elim)
  refine ⟨l,?_⟩
  change Layout leaf l r (List.finRange n)
  rw [eq]
  exact h

end Walk
