import Growth1324.Upper.Layers.MaskRecovery

/-! # Section 3.2, Lemma 5, the layers of an avoider -/

noncomputable section

namespace Tests.Paper.Layers

def beforeIn (p : Walk.Block) (i : ℕ) (x y : Fin p.1) : Prop :=
  if i % 2 = 0 then p.2.val y < p.2.val x else x < y

def cut (p : Walk.Block) : ℕ → Set (Fin p.1) × Set (Fin p.1) :=
  Nat.rec (motive := fun _ => Set (Fin p.1) × Set (Fin p.1))
    ({x | x.val = 0}, {x | x.val ≠ 0})
    (fun i s =>
      let nextLayer : Set (Fin p.1) :=
        {x | x ∈ s.2 ∧ ∃ y ∈ s.1, beforeIn p i x y}
      (nextLayer, s.2 \ nextLayer))

def D (p : Walk.Block) (i : ℕ) : Set (Fin p.1) := (cut p i).1

def Staircase (p : Walk.Block) : Prop :=
  (∀ i : ℕ, ∀ x ∈ D p i, ∀ y ∈ D p i, ∀ z ∈ D p i, x < y → y < z →
    ¬ (if i % 2 = 0 then p.2.val x < p.2.val z ∧ p.2.val z < p.2.val y
       else p.2.val y < p.2.val x ∧ p.2.val x < p.2.val z)) ∧
  (∀ i : ℕ, ∀ x ∈ D p i, ∀ y ∈ D p (i + 1),
    if i % 2 = 0 then x < y else p.2.val y < p.2.val x) ∧
  (∀ i j : ℕ, i + 1 < j → ∀ x ∈ D p i, ∀ y ∈ D p j,
    x < y ∧ p.2.val y < p.2.val x)

def Reads (p : Walk.Block) (i : ℕ) (S : Set (Fin p.1))
    (u : List (Fin p.1)) : Prop :=
  u.Pairwise (beforeIn p i) ∧ (∀ x : Fin p.1, x ∈ u ↔ x ∈ S)

def LayerForest (p : Walk.Block) (i : ℕ) (f : StanleyWilf.Forest) : Prop :=
  ∃ u v : List (Fin p.1),
    Reads p i (D p i) u ∧ Reads p (i + 1) (D p i) v ∧
    StanleyWilf.Tracks f u v.reverse

def Joint (p : Walk.Block) (i : ℕ) (w : List Bool) : Prop :=
  ∃ u v m : List (Fin p.1),
    Reads p i (D p i) u ∧ Reads p i (D p (i + 1)) v ∧
    Reads p i (D p i ∪ D p (i + 1)) m ∧ Walk.Weave w u v m

def Records (p : Walk.Block) (fs : List StanleyWilf.Forest)
    (ws : List (List Bool)) : Prop :=
  fs.length = ws.length + 1 ∧
  (∀ i : ℕ, (D p i).Nonempty ↔ i < fs.length) ∧
  (∀ (i : ℕ) (hi : i < fs.length), LayerForest p i (fs.get ⟨i, hi⟩)) ∧
  (∀ (i : ℕ) (hi : i < ws.length), Joint p i (ws.get ⟨i, hi⟩))

open StanleyWilf

variable {p : Walk.Block} {i : ℕ}

private def E (p : Walk.Block) (i : ℕ) := (cut p i).2

private theorem step {x : Fin p.1} :
    x ∈ D p (i + 1) ↔ x ∈ E p i ∧ ∃ y ∈ D p i, beforeIn p i x y := Iff.rfl

private theorem rest {x : Fin p.1} :
    x ∈ E p (i + 1) ↔ x ∈ E p i ∧ x ∉ D p (i + 1) := Iff.rfl

private theorem apart {x : Fin p.1} (h : x ∈ D p i) (k : x ∈ E p i) : False := by
  cases i with
  | zero => exact (show x.val ≠ 0 from k) h
  | succ i => exact (rest.mp k).2 h

private theorem parity (i : ℕ) : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega

private theorem period (p : Walk.Block) (i : ℕ) :
    beforeIn p (i + 2) = beforeIn p i := by
  funext x y
  simp only [beforeIn, show (i + 2) % 2 = i % 2 by omega]

private theorem ahead {x y z : Fin p.1}
    (a : beforeIn p i x y) (b : beforeIn p i y z) : beforeIn p i x z := by
  by_cases e : i % 2 = 0
  · simp only [beforeIn,ite_eq_left e] at a b ⊢
    exact lt_trans b a
  · simp only [beforeIn,ite_eq_right e] at a b ⊢
    exact lt_trans a b

private theorem opposite {x y : Fin p.1} (ne : x ≠ y) (h : ¬ beforeIn p i y x) :
    beforeIn p i x y := by
  by_cases e : i % 2 = 0
  · simp only [beforeIn,ite_eq_left e] at h ⊢
    exact lt_of_le_of_ne (le_of_not_gt h) (p.2.val.injective.ne ne.symm)
  · simp only [beforeIn,ite_eq_right e] at h ⊢
    exact lt_of_le_of_ne (le_of_not_gt h) ne

private theorem behind {x y : Fin p.1} (hx : x ∈ D p i) (hy : y ∈ E p (i + 1)) :
    beforeIn p i x y := by
  obtain ⟨old,miss⟩ := rest.mp hy
  exact opposite (fun e => apart hx (e.symm ▸ old))
    (fun h => miss (step.mpr ⟨old,x,hx,h⟩))

private theorem side {x y : Fin p.1} (hx : x ∈ D p i) (hy : y ∈ E p i) :
    beforeIn p (i + 1) x y := by
  cases i with
  | zero =>
    change x.val = 0 at hx
    change y.val ≠ 0 at hy
    change x.val < y.val
    omega
  | succ j =>
    obtain ⟨_,a,ha,h⟩ := step.mp hx
    change beforeIn p (j+2) x y
    rw [period]
    exact ahead h (behind ha hy)

private theorem far {x y : Fin p.1} (hx : x ∈ D p i) (hy : y ∈ E p (i + 1)) :
    x < y ∧ p.2.val y < p.2.val x := by
  have a := side hx (rest.mp hy).1
  have b := behind hx hy
  by_cases e : i % 2 = 0
  · have odd : (i+1) % 2 ≠ 0 := by omega
    rw [beforeIn,ite_eq_right odd] at a
    rw [beforeIn,ite_eq_left e] at b
    exact ⟨a,b⟩
  · rw [beforeIn,ite_eq_left ((parity i).mpr e)] at a
    rw [beforeIn,ite_eq_right e] at b
    exact ⟨b,a⟩

private theorem earlier {j : ℕ} (h : i ≤ j) {x : Fin p.1} (hx : x ∈ E p j) :
    x ∈ E p i := by
  induction h with
  | refl => exact hx
  | step _ ih => exact ih (rest.mp hx).1

private theorem geometry (p : Walk.Block) : Staircase p := by
  refine ⟨?_,?_,?_⟩
  · intro i x hx y hy z hz xy yz
    cases i with
    | zero =>
      change x.val = 0 at hx
      change y.val = 0 at hy
      exact (xy.ne (Fin.ext (hx.trans hy.symm))).elim
    | succ i =>
      by_cases e : i % 2 = 0
      · obtain ⟨_,a,ha,ay⟩ := step.mp hy
        have ax := side ha (step.mp hx).1
        have odd : (i+1) % 2 ≠ 0 := by omega
        rw [beforeIn,ite_eq_left e] at ay
        rw [beforeIn,ite_eq_right odd] at ax
        rw [ite_eq_right odd]
        exact fun h => p.2.property a x y z ax xy yz ay h.1 h.2
      · obtain ⟨_,a,ha,za⟩ := step.mp hz
        have ya := side ha (step.mp hy).1
        have even := (parity i).mpr e
        rw [beforeIn,ite_eq_right e] at za
        rw [beforeIn,ite_eq_left even] at ya
        rw [ite_eq_left even]
        exact fun h => p.2.property x y z a xy yz za h.1 h.2 ya
  · intro i x hx y hy
    have h := side hx (step.mp hy).1
    by_cases e : i % 2 = 0 <;> simpa [beforeIn,parity,e] using h
  · rintro i (_ | j) h x hx y hy
    · omega
    · exact far hx (earlier (by omega) (step.mp hy).1)

private theorem missed {x : Fin p.1} (h : x ∉ E p i) :
    ∃ j ≤ i, x ∈ D p j := by
  induction i with
  | zero =>
    change ¬ x.val ≠ 0 at h
    exact ⟨0,le_rfl,not_not.mp h⟩
  | succ i ih =>
    by_cases a : x ∈ D p (i+1)
    · exact ⟨i+1,le_rfl,a⟩
    obtain ⟨j,hj,hx⟩ := ih (fun b => h (rest.mpr ⟨b,a⟩))
    exact ⟨j,Nat.le_succ_of_le hj,hx⟩

private theorem exhausted (ind : Walk.Indecomposable p)
    (stop : ¬ (D p (i+1)).Nonempty) : ∀ x, x ∉ E p i := by
  classical
  let s := (List.finRange p.1).filter (fun x => decide (x ∈ E p i))
  have mem (x : Fin p.1) : x ∈ s ↔ x ∈ E p i := by simp [s]
  let a : Fin p.1 := ⟨0,ind.1⟩
  have empty : s = [] := by
    apply Walk.exhaust p.2 ind
    · exact ⟨a,fun h => apart (i := 0) (x := a) (p := p) rfl
        (earlier (Nat.zero_le i) ((mem a).mp h))⟩
    intro x hx y hy
    obtain ⟨j,hj,dx⟩ := missed (i := i) (p := p) (x := x) (fun h => hx ((mem x).mpr h))
    have ey : y ∈ E p (i+1) := rest.mpr
      ⟨(mem y).mp hy,fun h => stop ⟨y,h⟩⟩
    exact far dx (earlier (Nat.succ_le_succ hj) ey)
  intro x hx
  have t := (mem x).mpr hx
  simp [empty] at t

private theorem active_before {j : ℕ} (le : i ≤ j) (h : (D p j).Nonempty) :
    (D p i).Nonempty := by
  induction le with
  | refl => exact h
  | step _ ih =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨_,y,hy,_⟩ := step.mp hx
    exact ih ⟨y,hy⟩

private theorem cutoff (ind : Walk.Indecomposable p) :
    ∃ k : ℕ, ∀ i : ℕ, (D p i).Nonempty ↔ i < k + 1 := by
  classical
  have gap : ∃ j : ℕ, ¬ (D p j).Nonempty := by
    by_contra h
    have active (j : ℕ) : (D p j).Nonempty := not_not.mp (fun hn => h ⟨j,hn⟩)
    have all (j : Fin (p.1 + 1)) : ∃ x, x ∈ D p j.val := active j.val
    let f (j : Fin (p.1+1)) := Classical.choose (all j)
    have hf (j : Fin (p.1+1)) : f j ∈ D p j.val := Classical.choose_spec (all j)
    have diff (a b : Fin (p.1 + 1)) (ab : a < b) (eq : f a = f b) : False := by
      have fb := hf b
      cases e : b.val with
      | zero =>
        change a.val < b.val at ab
        omega
      | succ j =>
        rw [e] at fb
        change a.val < b.val at ab
        rw [← eq] at fb
        exact apart (hf a) (earlier (by omega) (step.mp fb).1)
    have inj : Function.Injective f := by
      intro a b eq
      rcases lt_trichotomy a b with l | e | g
      · exact (diff a b l eq).elim
      · exact e
      · exact (diff b a g eq.symm).elim
    have small := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin,Fintype.card_fin] at small
    omega
  have stop := Nat.find_spec gap
  have start : (D p 0).Nonempty := ⟨⟨0,ind.1⟩,rfl⟩
  have pos : 0 < Nat.find gap := Nat.pos_of_ne_zero (fun e => stop (e.symm ▸ start))
  refine ⟨Nat.find gap - 1,fun j => ?_⟩
  rw [Nat.sub_add_cancel pos]
  constructor
  · intro hj
    exact lt_of_not_ge (fun le => stop (active_before le hj))
  · intro hj
    exact not_not.mp (Nat.find_min gap hj)

private theorem coverage (ind : Walk.Indecomposable p) :
    ∀ x : Fin p.1, ∃ i : ℕ, x ∈ D p i := by
  obtain ⟨k,hk⟩ := cutoff ind
  have stop := mt (hk (k+1)).mp (lt_irrefl _)
  intro x
  obtain ⟨j,_,hj⟩ := missed (exhausted ind stop x)
  exact ⟨j,hj⟩

private def dir (i : ℕ) : Bool := if i % 2 = 0 then false else true

private theorem flipDir (i : ℕ) : dir (i+1) = !(dir i) := by
  by_cases h : i % 2 = 0 <;> simp [dir,parity,h]

private theorem axis_iff {x y : Fin p.1} :
    Walk.axis p.2 (dir i) x < Walk.axis p.2 (dir i) y ↔ beforeIn p i x y := by
  by_cases h : i % 2 = 0
  · have e : dir i = false := by simp [dir,h]
    rw [e,beforeIn,ite_eq_left h]
    exact Fin.rev_lt_rev
  · simp [dir,Walk.axis,beforeIn,h]

private theorem runs {S : Set (Fin p.1)} {u : List (Fin p.1)} (r : Reads p i S u) :
    Walk.Runs p.2 (dir i) u :=
  r.1.imp (fun h => axis_iff.mpr h)

private theorem same {S : Set (Fin p.1)} {u v : List (Fin p.1)}
    (r : Reads p i S u) (s : Reads p i S v) : u = v :=
  Walk.same_order p.2 (runs r) (runs s) (fun x => (r.2 x).trans (s.2 x).symm)

private def down (p : Walk.Block) := (List.finRange p.1).reverse.map p.2.val.symm

private theorem down_order (p : Walk.Block) : Reads p 0 Set.univ (down p) := by
  unfold down
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_reverse.mpr
    simpa [beforeIn] using (List.sortedLT_finRange p.1).pairwise
  · intro x
    exact iff_of_true (List.mem_map.mpr ⟨p.2.val x,by simp,p.2.val.symm_apply_apply x⟩)
      (Set.mem_univ x)

private theorem across_order (p : Walk.Block) :
    Reads p 1 Set.univ (List.finRange p.1) :=
  ⟨(List.sortedLT_finRange p.1).pairwise,by simp⟩

private theorem reading (p : Walk.Block) (i : ℕ) (S : Set (Fin p.1)) :
    ∃ u, Reads p i S u := by
  classical
  have full : ∃ u, Reads p i Set.univ u := by
    by_cases h : i % 2 = 0
    · refine ⟨down p,?_,(down_order p).2⟩
      apply (down_order p).1.imp
      intro x y hxy
      rw [beforeIn,ite_eq_left h]
      exact hxy
    · refine ⟨List.finRange p.1,?_,(across_order p).2⟩
      apply (across_order p).1.imp
      intro x y hxy
      rw [beforeIn,ite_eq_right h]
      exact hxy
  obtain ⟨v,hv⟩ := full
  refine ⟨v.filter (fun x => decide (x ∈ S)),hv.1.filter _,?_⟩
  intro x
  simp [hv.2 x]

private theorem forest_at (i : ℕ) (active : (D p i).Nonempty) :
    ∃ f, LayerForest p i f := by
  cases i with
  | zero =>
    obtain ⟨a,ha⟩ := active
    change a.val = 0 at ha
    have one (x : Fin p.1) : x ∈ [a] ↔ x ∈ D p 0 := by
      change x ∈ [a] ↔ x.val = 0
      rw [List.mem_singleton, ← ha, Fin.ext_iff]
    exact ⟨.node .nil .nil,[a],[a],⟨List.pairwise_singleton _ _,one⟩,
      ⟨List.pairwise_singleton _ _,one⟩,Tracks.node a .nil .nil⟩
  | succ i =>
    obtain ⟨z,hz⟩ := reading p (i+1) (D p (i+1))
    obtain ⟨j,hj⟩ := reading p i (D p (i+1))
    obtain ⟨u,hu⟩ := reading p i (D p i)
    obtain ⟨x,hx⟩ := active
    obtain ⟨_,y,hy,_⟩ := step.mp hx
    obtain ⟨a,ha,top⟩ := u.toFinset.exists_max_image (Walk.axis p.2 (dir i))
      ⟨y,List.mem_toFinset.mpr ((hu.2 y).mpr hy)⟩
    have da := (hu.2 a).mp (List.mem_toFinset.mp ha)
    have ord := runs hz
    rw [flipDir] at ord
    obtain ⟨f,hf⟩ := Walk.anchored p.2 (dir i) z j a ord (runs hj)
      (fun b => (hz.2 b).trans (hj.2 b).symm)
      (fun b hb => by
        obtain ⟨_,c,hc,bc⟩ := step.mp ((hz.2 b).mp hb)
        exact lt_of_lt_of_le (axis_iff.mpr bc) (top c (List.mem_toFinset.mpr ((hu.2 c).mpr hc))))
      (fun b hb => by
        rw [← flipDir]
        exact axis_iff.mpr (side da (step.mp ((hz.2 b).mp hb)).1))
    refine ⟨f.mirror,z,j,hz,?_,hf⟩
    change Reads p (i+2) (D p (i+1)) j
    unfold Reads
    rw [period]
    exact hj

private theorem joint_at (p : Walk.Block) (i : ℕ) : ∃ w, Joint p i w := by
  classical
  obtain ⟨m,hm⟩ := reading p i (D p i ∪ D p (i+1))
  let d := fun x : Fin p.1 => decide (x ∈ D p i)
  refine ⟨m.map d,m.filter d,m.filter (fun x => !(d x)),m,
    ⟨hm.1.filter _,?_⟩,⟨hm.1.filter _,?_⟩,hm,Walk.paint_weave m d⟩
  · intro x
    simp only [List.mem_filter,d,decide_eq_true_eq,hm.2 x,Set.mem_union]
    exact ⟨And.right,fun h => ⟨Or.inl h,h⟩⟩
  · intro x
    have dis (h : x ∈ D p (i+1)) (b : x ∈ D p i) := apart b (step.mp h).1
    have eq : x ∈ m.filter (fun x => !(d x)) ↔ x ∈ m ∧ x ∉ D p i := by
      simp [d]
    rw [eq,hm.2 x,Set.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,dis h⟩⟩

private theorem in_merge {u v m : List (Fin p.1)} {w : List Bool}
    (h : Walk.Weave w u v m) : ∀ x ∈ v, x ∈ m := by
  induction h with
  | nil => simp
  | first a _ ih =>
    intro x hx
    exact List.mem_cons.mpr (.inr (ih x hx))
  | second a _ ih =>
    intro x hx
    exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (ih x))

private theorem ends {u v m : List (Fin p.1)} {w : List Bool}
    (h : Walk.Weave w u v m) (ord : m.Pairwise (beforeIn p i))
    (later : ∀ x ∈ v, ∃ y ∈ u, beforeIn p i x y) (ne : w ≠ []) :
    w.getLast? = some true := by
  induction h with
  | nil => exact (ne rfl).elim
  | @first w u v m a t ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp ord
    have nextLater (x) (hx : x ∈ v) : ∃ y ∈ u, beforeIn p i x y := by
      obtain ⟨y,hy,xy⟩ := later x hx
      rcases List.mem_cons.mp hy with rfl | hy
      · have mem := in_merge (p := p) t x hx
        exact (lt_asymm (axis_iff.mpr xy) (axis_iff.mpr (front x mem))).elim
      · exact ⟨y,hy,xy⟩
    cases w with
    | nil => rfl
    | cons b w => exact ih tail nextLater (List.cons_ne_nil _ _)
  | @second w u v m a t ih =>
    cases w with
    | nil =>
      cases t
      obtain ⟨y,hy,_⟩ := later a (by simp)
      simp at hy
    | cons b w =>
      exact ih (List.pairwise_cons.mp ord).2
        (fun x hx => later x (List.mem_cons.mpr (.inr hx))) (List.cons_ne_nil _ _)

private theorem last_point (active : (D p (i+1)).Nonempty) {w : List Bool}
    (j : Joint p i w) : w.getLast? = some true := by
  obtain ⟨u,v,m,hu,hv,hm,t⟩ := j
  apply ends t hm.1
  · intro x hx
    obtain ⟨_,y,hy,h⟩ := step.mp ((hv.2 x).mp hx)
    exact ⟨y,(hu.2 y).mpr hy,h⟩
  · rintro rfl
    cases t
    obtain ⟨x,hx⟩ := active
    have bad := (hv.2 x).mpr hx
    simp at bad

private theorem make_records (ind : Walk.Indecomposable p) :
    ∃ fs ws, Records p fs ws := by
  obtain ⟨k,hk⟩ := cutoff ind
  have f (j : Fin (k+1)) := forest_at j.val ((hk j.val).mpr j.isLt)
  have g (j : Fin k) := joint_at p j.val
  let fs (j : Fin (k+1)) := Classical.choose (f j)
  let ws (j : Fin k) := Classical.choose (g j)
  have hf (j : Fin (k+1)) : LayerForest p j.val (fs j) := Classical.choose_spec (f j)
  have hw (j : Fin k) : Joint p j.val (ws j) := Classical.choose_spec (g j)
  refine ⟨List.ofFn fs,List.ofFn ws,?_,?_,?_,?_⟩
  · simp
  · simpa only [List.length_ofFn] using hk
  · intro j hj
    have h : j < k+1 := by simpa using hj
    simpa only [List.get_eq_getElem,List.getElem_ofFn] using hf ⟨j,h⟩
  · intro j hj
    have h : j < k := by simpa using hj
    simpa only [List.get_eq_getElem,List.getElem_ofFn] using hw ⟨j,h⟩

/- Recovery uses the two orders of the remaining points. At a step the
outgoing order starts with a joint reading. The incoming order starts
with one layer alone. The roles of the two orders then switch. -/
private def Trail {A : Type} :
    List Forest → List (List Bool) → List A → List A → Prop
  | [], _, _, _ => False
  | f :: _, [], o, r => Tracks f o r.reverse
  | f :: fs, w :: ws, o, r =>
    ∃ u v j m s q : List A, Tracks f u v.reverse ∧ Walk.Weave w u j m ∧
      o = m ++ q ∧ r = v ++ s ∧ Trail fs ws s (j ++ q)

private theorem in_length {A B : Type} {f : Forest} {u v : List A} {a b : List B}
    (t : Tracks f u v.reverse) (t' : Tracks f a b.reverse) : v.length = b.length := by
  have e := t.perm.length_eq
  have e' := t'.perm.length_eq
  rw [List.length_reverse] at e e'
  exact e.symm.trans (((t.length 0).symm.trans (t'.length 0)).trans e')

private theorem trail_length {A B : Type} {fs : List Forest} {ws : List (List Bool)}
    {o r : List A} {a b : List B} (h : Trail fs ws o r) (k : Trail fs ws a b) :
    o.length = a.length ∧ r.length = b.length := by
  induction ws generalizing fs o r a b with
  | nil =>
    cases fs with
    | nil => exact False.elim h
    | cons f fs =>
      rw [Trail] at h k
      exact ⟨(h.length 0).symm.trans (k.length 0),in_length h k⟩
  | cons w ws ih =>
    cases fs with
    | nil => exact False.elim h
    | cons f fs =>
      rw [Trail] at h k
      obtain ⟨u,v,j,m,s,q,t,we,rfl,rfl,h⟩ := h
      obtain ⟨u',v',j',m',s',q',t',we',rfl,rfl,k⟩ := k
      obtain ⟨es,eq⟩ := ih h k
      rw [List.length_append,List.length_append] at eq
      have ej := (Walk.weave_len we).2.trans (Walk.weave_len we').2.symm
      have em := (Walk.weave_len we).1.trans (Walk.weave_len we').1.symm
      have ev := in_length t t'
      simp only [List.length_append]
      constructor <;> omega

private theorem trail_unique {A : Type} {fs : List Forest} {ws : List (List Bool)}
    {o r a b : List A} (h : Trail fs ws o r) (k : Trail fs ws a b) :
    o = a ↔ r = b := by
  induction ws generalizing fs o r a b with
  | nil =>
    cases fs with
    | nil => exact False.elim h
    | cons f fs =>
      rw [Trail] at h k
      constructor
      · rintro rfl
        exact List.reverse_inj.mp (h.unique k)
      rintro rfl
      exact h.reflect.unique k.reflect
  | cons w ws ih =>
    cases fs with
    | nil => exact False.elim h
    | cons f fs =>
      rw [Trail] at h k
      obtain ⟨u,v,j,m,s,q,t,we,rfl,rfl,h⟩ := h
      obtain ⟨u',v',j',m',s',q',t',we',rfl,rfl,k⟩ := k
      have tail := ih h k
      have weave := Walk.weave_unique we we'
      obtain ⟨ml,jl⟩ := Walk.weave_len we
      obtain ⟨ml',jl'⟩ := Walk.weave_len we'
      constructor
      · intro e
        obtain ⟨em,eq⟩ := List.append_inj e (ml.trans ml'.symm)
        obtain ⟨eu,ej⟩ := weave.mp em
        subst u'
        have ev := List.reverse_inj.mp (t.unique t')
        have es := tail.mpr (by rw [ej,eq])
        rw [ev,es]
      intro e
      obtain ⟨ev,es⟩ := List.append_inj e (in_length t t')
      subst v'
      obtain ⟨ej,eq⟩ := List.append_inj (tail.mp es) (jl.trans jl'.symm)
      have em := weave.mpr ⟨t.reflect.unique t'.reflect,ej⟩
      rw [em,eq]

private theorem joined {S T : Set (Fin p.1)} {u v : List (Fin p.1)}
    (a : Reads p i S u) (b : Reads p i T v)
    (sep : ∀ x ∈ S, ∀ y ∈ T, beforeIn p i x y) : Reads p i (S ∪ T) (u ++ v) := by
  refine ⟨List.pairwise_append.mpr ⟨a.1,b.1,?_⟩,?_⟩
  · intro x hx y hy
    exact sep x ((a.2 x).mp hx) y ((b.2 y).mp hy)
  · intro x
    rw [List.mem_append,a.2 x,b.2 x,Set.mem_union]

private theorem together (p : Walk.Block) (i : ℕ) :
    D p (i+1) ∪ E p (i+1) = E p i := by
  ext x
  rw [Set.mem_union,rest]
  constructor
  · exact fun h => h.elim (fun hx => (step.mp hx).1) And.left
  · intro h
    by_cases e : x ∈ D p (i+1)
    · exact Or.inl e
    · exact Or.inr ⟨h,e⟩

private def Segment (p : Walk.Block) (i : ℕ) (fs : List Forest)
    (ws : List (List Bool)) : Prop :=
  fs.length = ws.length + 1 ∧
  (∀ j : ℕ, (D p (i+j)).Nonempty ↔ j < fs.length) ∧
  (∀ (j : ℕ) (h : j < fs.length), LayerForest p (i+j) (fs.get ⟨j,h⟩)) ∧
  (∀ (j : ℕ) (h : j < ws.length), Joint p (i+j) (ws.get ⟨j,h⟩))

private theorem shift {f : Forest} {fs : List Forest} {w : List Bool}
    {ws : List (List Bool)} (s : Segment p i (f::fs) (w::ws)) :
    Segment p (i+1) fs ws := by
  obtain ⟨len,active,forests,words⟩ := s
  refine ⟨Nat.succ.inj len,?_,?_,?_⟩
  · intro j
    rw [show i+1+j = i+(j+1) by omega]
    exact (active (j+1)).trans Nat.succ_lt_succ_iff
  · intro j hj
    rw [show i+1+j = i+(j+1) by omega]
    exact forests (j+1) (Nat.succ_lt_succ hj)
  · intro j hj
    rw [show i+1+j = i+(j+1) by omega]
    exact words (j+1) (Nat.succ_lt_succ hj)

private theorem trace_segment (ind : Walk.Indecomposable p)
    {fs : List Forest} {ws : List (List Bool)} (h : Segment p i fs ws) :
    ∃ o r, Reads p i (D p i ∪ E p i) o ∧
      Reads p (i+1) (D p i ∪ E p i) r ∧ Trail fs ws o r := by
  induction ws generalizing fs i with
  | nil =>
    cases fs with
    | nil => have bad := h.1; simp at bad
    | cons f fs =>
      have stop : ¬ (D p (i+1)).Nonempty := by
        intro a
        have b := (h.2.1 1).mp a
        rw [h.1] at b
        exact (lt_irrefl 1) b
      have e : E p i = ∅ := by
        ext x
        exact iff_of_false (exhausted ind stop x) (by simp)
      obtain ⟨u,v,hu,hv,t⟩ := h.2.2.1 0 (Nat.zero_lt_succ _)
      rw [e,Set.union_empty]
      exact ⟨u,v,hu,hv,t⟩
  | cons w ws ih =>
    cases fs with
    | nil => have bad := h.1; simp at bad
    | cons f fs =>
      obtain ⟨u,v,hu,hv,t⟩ := h.2.2.1 0 (Nat.zero_lt_succ _)
      obtain ⟨a,j,m,ha,hj,hm,we⟩ := h.2.2.2 0 (Nat.zero_lt_succ _)
      have matchU : u = a := same hu ha
      subst a
      obtain ⟨s,r,hs,hr,tail⟩ := ih (shift h)
      obtain ⟨q,hq⟩ := reading p i (E p (i+1))
      change Reads p (i+2) (D p (i+1) ∪ E p (i+1)) r at hr
      unfold Reads at hr
      rw [period] at hr
      have eq : r = j ++ q := same (p := p) (i := i) (S := D p (i+1) ∪ E p (i+1)) hr
        (joined hj hq (fun x hx y hy => by
          have lt := side hx hy
          change beforeIn p (i+2) x y at lt
          rw [period] at lt
          exact lt))
      rw [eq] at tail
      rw [together] at hs
      refine ⟨m ++ q,v ++ s,?_,joined hv hs (fun _ hx _ hy => side hx hy),?_⟩
      · have out := joined hm hq (fun x hx y hy => by
          rcases hx with dx | dx
          · exact behind dx hy
          · have lt := side dx hy
            change beforeIn p (i+2) x y at lt
            rw [period] at lt
            exact lt)
        rw [Set.union_assoc,together] at out
        exact out
      · rw [Trail]
        exact ⟨u,v,j,m,s,q,t,we,rfl,rfl,tail⟩

private theorem trace_record (ind : Walk.Indecomposable p)
    {fs : List Forest} {ws : List (List Bool)} (h : Records p fs ws) :
    Trail fs ws (down p) (List.finRange p.1) := by
  have start : Segment p 0 fs ws := by
    simpa only [Segment,Nat.zero_add,Records] using h
  obtain ⟨o,r,ho,hr,t⟩ := trace_segment ind start
  have all : D p 0 ∪ E p 0 = Set.univ := by
    ext x
    exact iff_of_true (show x.val = 0 ∨ x.val ≠ 0 from em _) (Set.mem_univ x)
  rw [all] at ho hr
  rw [same ho (down_order p),same hr (across_order p)] at t
  exact t

private theorem recover {p q : Walk.Block}
    (ip : Walk.Indecomposable p) (iq : Walk.Indecomposable q)
    {fs : List Forest} {ws : List (List Bool)}
    (h : Records p fs ws) (k : Records q fs ws) : p = q := by
  obtain ⟨n,p⟩ := p
  obtain ⟨m,q⟩ := q
  have l := trace_record ip h
  have r := trace_record iq k
  have e : n = m := by
    simpa only [List.length_finRange] using (trail_length l r).2
  subst m
  have eq : (List.finRange n).reverse.map p.val.symm =
      (List.finRange n).reverse.map q.val.symm := (trail_unique l r).mpr rfl
  have inv : p.val.symm = q.val.symm := by
    apply Equiv.ext
    intro j
    exact List.map_inj_left.mp eq j (by simp)
  have b : p = q := Subtype.ext (congrArg Equiv.symm inv)
  rw [b]

end Tests.Paper.Layers

open Tests.Paper.Layers

theorem Tests.Paper.Layers.printed_layers :
(∀ p : Walk.Piece,
  (∀ x : Fin p.val.1, ∃ i : ℕ, x ∈ D p.val i) ∧
  Staircase p.val ∧
  (∃ fs ws, Records p.val fs ws) ∧
  (∀ (i : ℕ) (w : List Bool), (D p.val (i + 1)).Nonempty →
    Joint p.val i w → w.getLast? = some true)) ∧
(∀ (p q : Walk.Piece) (fs : List StanleyWilf.Forest) (ws : List (List Bool)),
  Records p.val fs ws → Records q.val fs ws → p.val = q.val) := by
  constructor
  · intro p
    exact ⟨Tests.Paper.Layers.coverage p.property,Tests.Paper.Layers.geometry p.val,
      Tests.Paper.Layers.make_records p.property,
      fun _ _ active j => Tests.Paper.Layers.last_point active j⟩
  · intro p q _ _ h k
    exact Tests.Paper.Layers.recover p.property q.property h k

/-- info: 'Tests.Paper.Layers.printed_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Paper.Layers.printed_layers

end
