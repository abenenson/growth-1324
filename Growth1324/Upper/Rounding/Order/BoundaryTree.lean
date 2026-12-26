import Growth1324.Upper.Rounding.Order.OpenTree

/-! The structural check is satisfiable for each finite indexing of boundary sites. -/
namespace Folded.Order
open Contour Function

theorem origin (s : State) :
    ∃ (i : Site) (k : ℕ), k < 11 ∧ advance^[k] (enter i) = s := by
  obtain ⟨v,hv⟩ := s
  induction hv with
  | nil => exact ⟨start,0,by decide,rfl⟩
  | down h _ => exact ⟨after _ h,0,by decide,rfl⟩
  | up h ih =>
    obtain ⟨i,k,hk,eq⟩ := ih
    by_cases ht : k = 10
    · subst k
      exact ⟨i,10,by decide, (stable (enter i)).symm.trans (congrArg advance eq)⟩
    exact ⟨i,k+1,by omega, (iterate_succ_apply' _ _ _).trans (congrArg advance eq)⟩

theorem finite_list {n : ℕ} (e : Site ≃ Fin n) :
    ∃ l : List State, ∀ s, s ∈ l := by
  refine ⟨(List.finRange n).flatMap (fun i =>
    (List.range 11).map fun k => advance^[k] (Scan.init e i)),fun s => ?_⟩
  obtain ⟨i,k,hk,eq⟩ := origin s
  refine List.mem_flatMap.mpr ⟨e i,List.mem_finRange _,List.mem_map.mpr
    ⟨k,List.mem_range.mpr hk,?_⟩⟩
  simpa only [Scan.init, Equiv.symm_apply_apply] using eq

variable {B : Book}

theorem cons_valid (p : State) (s : State) (x : Literal) (c t : Forest) :
    valid B p (.cons s x c t) = true ↔
    (advance s = p ∧ s ≠ ao ∧ x = expected B s) ∧ valid B s c = true ∧ valid B p t = true := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- If its open parent is present, a non-root state can be added to the keys of a valid forest, up to permutation. -/
theorem place (s : State) (hn : s ≠ ao) (p : State) (f : Forest)
    (ok : valid B p f = true) (parent : advance s ∈ p :: keys f) :
    ∃ g, valid B p g = true ∧ (keys g).Perm (s :: keys f) := by
  induction f generalizing p with
  | nil =>
    have eq : advance s = p := List.mem_singleton.mp parent
    exact ⟨.cons s (expected B s) .nil .nil,
      (cons_valid ..).mpr ⟨⟨eq,hn,rfl⟩,rfl,rfl⟩, List.Perm.refl _⟩
  | cons a x c t hc ht =>
    obtain ⟨ha,vc,vt⟩ := (cons_valid ..).mp ok
    rw [keys, List.mem_cons, List.mem_cons, List.mem_append] at parent
    rcases parent with hp | hp
    · exact ⟨.cons s (expected B s) .nil (.cons a x c t),
        (cons_valid ..).mpr ⟨⟨hp,hn,rfl⟩,rfl,(cons_valid ..).mpr ⟨ha,vc,vt⟩⟩, List.Perm.refl _⟩
    by_cases child : advance s ∈ a :: keys c
    · obtain ⟨g,vg,perm⟩ := hc a vc child
      refine ⟨.cons a x g t,(cons_valid ..).mpr ⟨ha,vg,vt⟩,?_⟩
      rw [keys, keys]
      exact ((perm.append_right (keys t)).cons a).trans (List.Perm.swap ..)
    have tail : advance s ∈ p :: keys t := by
      rw [List.mem_cons] at child ⊢
      exact Or.inr ((hp.resolve_left (fun h => child (.inl h))).resolve_left (fun h => child (.inr h)))
    obtain ⟨g,vg,perm⟩ := ht p vt tail
    refine ⟨.cons a x c g,(cons_valid ..).mpr ⟨ha,vc,vg⟩,?_⟩
    rw [keys, keys]
    exact (((perm.append_left (keys c)).trans List.perm_middle).cons a).trans (List.Perm.swap ..)

def PartialTree (B : Book) (f : Forest) :=
  valid B ao f = true ∧ (ao :: keys f).Nodup

theorem extend (k : ℕ) (s : State) (root : advance^[k] s = ao) (f : Forest)
    (ok : PartialTree B f) :
    ∃ g, PartialTree B g ∧ s ∈ ao :: keys g ∧ ∀ i ∈ ao :: keys f, i ∈ ao :: keys g := by
  induction k generalizing s with
  | zero =>
    change s = ao at root
    exact ⟨f,ok,List.mem_cons.mpr (.inl root),fun _ hi => hi⟩
  | succ k ih =>
    obtain ⟨t,vt,hp,keep⟩ := ih (advance s) root
    by_cases seen : s ∈ ao :: keys t
    · exact ⟨t,vt,seen,keep⟩
    have hn : s ≠ ao := fun eq => seen (List.mem_cons.mpr (.inl eq))
    obtain ⟨g,vg,perm⟩ := place s hn ao t vt.1 hp
    have all : (ao :: keys g).Perm (s :: ao :: keys t) :=
      (perm.cons ao).trans (List.Perm.swap ..)
    exact ⟨g,⟨vg,all.symm.nodup (List.nodup_cons.mpr ⟨seen,vt.2⟩)⟩,
      all.mem_iff.mpr List.mem_cons_self,
      fun i hi => all.mem_iff.mpr (List.mem_cons.mpr (.inr (keep i hi)))⟩

theorem spans (B : Book) (l : List State) :
    ∃ f, PartialTree B f ∧ ∀ i ∈ l, i ∈ ao :: keys f := by
  induction l with
  | nil => exact ⟨.nil,⟨rfl,by simp [keys]⟩,by simp⟩
  | cons s t ih =>
    obtain ⟨f,vf,cov⟩ := ih
    obtain ⟨g,vg,hs,keep⟩ := extend 10 s ((fixed_iff _).mp (stable s)) f vf
    exact ⟨g,vg,List.forall_mem_cons.mpr ⟨hs,fun i hi => keep i (cov i hi)⟩⟩

theorem exists_checked (B : Book) {n : ℕ} (e : Site ≃ Fin n) :
    ∃ T, check B T = true := by
  obtain ⟨l,hl⟩ := finite_list e
  obtain ⟨f,⟨vf,nd⟩,cov⟩ := spans B l
  have all (i : State) := cov i (hl i)
  refine ⟨⟨ao,expected B ao,f⟩,?_⟩
  rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, inventory, decide_eq_true_eq]
  exact ⟨⟨⟨rfl,rfl⟩,vf⟩,nd,all _,fun _ _ => ⟨all _,all _⟩⟩

end Folded.Order
