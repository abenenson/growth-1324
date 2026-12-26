module
prelude
public import Growth1324.Upper.Keys.Ranks.ForestWeights

@[expose] public section
namespace Graph
open Forest

variable {l : Nat} {x : Forest} {st : Stack}

theorem local_frame (l : Nat) (x y : Forest) (r : Nat) (st : Stack) {s i : Nat}
    (hv : vertices x = i+1) (hs : vertices x + weight ⟨l,y,st⟩ = s) :
    localRank l x ((y,r)::st) = catalan (s+1-kind l) +
      (total (widths (layer (kind l)) s) i +
        ((localRank l y st * catalan (i+1) + rankF x) * 8 + r)) := by
  rw [localRank,hs,hv,Nat.add_sub_cancel]

theorem local_encode (h : Proper l x st) :
    localRank l x st < layer (kind l) (weight ⟨l,x,st⟩) ∧
      ∀ fuel, weight ⟨l,x,st⟩ ≤ fuel →
        rebuild l fuel (weight ⟨l,x,st⟩) (localRank l x st) = (x,st) := by
  induction st generalizing x with
  | nil => exact local_bottom h
  | cons fr st ih =>
    obtain ⟨y,r⟩ := fr
    obtain ⟨hx,hr,hy⟩ := h
    obtain ⟨lt,recov⟩ := ih hy
    have pos := vertices_pos hx
    let i := vertices x - 1
    let s := vertices x + weight ⟨l,y,st⟩
    have hv : vertices x = i+1 := by unfold i; omega
    have ht : s-(i+1) = weight ⟨l,y,st⟩ := by unfold s; omega
    have hi : i < s := by unfold s; omega
    have fx := (forest_encode x).1
    have inv := forest_recover x
    rw [hv] at fx inv
    obtain ⟨hp,div,rem⟩ := pair_encode lt fx
    obtain ⟨hq,d8,r8⟩ := pair_encode hp hr
    have hw : (localRank l y st * catalan (i+1) + rankF x) * 8 + r <
        widths (layer (kind l)) s i := by rw [widths,ht]; exact hq
    obtain ⟨bound,eq⟩ := block_encode hi hw
    rw [frame_weight,local_frame l x y r st hv (s := s) rfl,layer_succ]
    refine ⟨Nat.add_lt_add_left bound _,?_⟩
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel =>
      have back := recov fuel (by omega)
      change rebuild l (fuel+1) (s+1) _ = _
      rw [rebuild,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
      simp only [Nat.add_sub_cancel_left,eq,ht,d8,r8,div,rem,inv,back]

theorem local_decode {t a fuel : Nat} (hf : t ≤ fuel) (ha : a < layer (kind l) t) :
    ∃ x st, rebuild l fuel t a = (x,st) ∧ Proper l x st ∧ weight ⟨l,x,st⟩ = t ∧
      localRank l x st = a := by
  induction fuel generalizing t a with
  | zero =>
    have e : t = 0 := by omega
    subst t
    exact False.elim (Nat.not_lt_zero a ha)
  | succ fuel ih =>
    cases t with
    | zero => exact False.elim (Nat.not_lt_zero a ha)
    | succ s =>
      rw [layer_succ] at ha
      rw [rebuild]
      split
      next small =>
        obtain ⟨hv,hr⟩ := forest_inverse small
        obtain ⟨hp,hs,hb⟩ := restore_spec (l := l) (s := s) hv
        exact ⟨_,_,rfl,hp,hs,by rw [localRank,hb,hr]⟩
      next large =>
        have lt : a - catalan (s+1-kind l) < total (widths (layer (kind l)) s) s := by omega
        obtain ⟨i,j,eq,hi,hj,ea⟩ := block_decode lt
        unfold widths at hj
        obtain ⟨hpp,r8,e8⟩ := pair_decode hj
        obtain ⟨hy,hx,ep⟩ := pair_decode hpp
        obtain ⟨y,st,back,py,wy,ry⟩ := ih (by omega) hy
        obtain ⟨vx,rx⟩ := forest_inverse hx
        let x := unrankF (i+1) (j/8%catalan (i+1))
        have hn : x ≠ z := by
          intro e
          change vertices x = i+1 at vx
          rw [e,vertices] at vx
          omega
        have es : vertices x + weight ⟨l,y,st⟩ = s := by unfold x; omega
        refine ⟨x,(y,j%8)::st,?_,⟨hn,r8,py⟩,?_,?_⟩
        · simp only [eq,back,x]
        · rw [frame_weight,es]
        · rw [local_frame _ _ _ _ _ vx es,ry,rx,ep,e8,ea]
          omega

/-- Within a class the weight is the major digit. The impossible
weight zero has width zero, even when the class is marked. -/
def span (j limit : Nat) := total (layer j) (limit+1)

def within (k : Key) :=
  total (layer (kind k.label)) (weight k) + localRank k.label k.active k.saved

def fromClass (l limit a : Nat) : Key :=
  let p := splitAt (layer (kind l)) (limit+1) a
  let q := rebuild l p.1 p.1 p.2
  ⟨l,q.1,q.2⟩

theorem class_encode {k : Key} {limit : Nat} (h : Proper k.label k.active k.saved)
    (hle : weight k ≤ limit) :
    within k < span (kind k.label) limit ∧ fromClass k.label limit (within k) = k := by
  obtain ⟨lt,back⟩ := local_encode h
  obtain ⟨ha,e⟩ := block_encode (Nat.lt_succ_of_le hle) lt
  refine ⟨ha,?_⟩
  simp only [fromClass,within,e,back (weight k) (Nat.le_refl _)]

theorem class_decode {limit a : Nat} (h : a < span (kind l) limit) (hb : Budget l limit) :
    Valid (fromClass l limit a) ∧ (fromClass l limit a).label = l ∧
      within (fromClass l limit a) = a := by
  obtain ⟨t,j,e,ht,hj,ea⟩ := block_decode h
  obtain ⟨x,st,eq,hp,hw,hr⟩ := local_decode (Nat.le_refl _) hj
  have ec : fromClass l limit a = ⟨l,x,st⟩ := by simp only [fromClass,e,eq]
  rw [ec]
  exact ⟨⟨hp,budget_down hb (by omega)⟩,rfl,by simp only [within,hw,hr,ea]⟩

end Graph
