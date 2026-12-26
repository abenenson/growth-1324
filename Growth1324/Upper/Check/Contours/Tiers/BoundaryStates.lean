import Growth1324.Upper.Rounding.Dyadic.ActiveInputs

/-! Check boundary words at their actual states. The additional state test can
carry close-word obligations for all lanes in the same traversal. -/
namespace Fused
open Contour Folded.Order Folded.Order.Arithmetic

def walkAll (f : Update) (test : State → ℕ → Bool) (up : ℕ) : Forest → Bool
  | .nil => true
  | .cons s x c t =>
    let v := f s x up
    test s v && walkAll f test v c && walkAll f test up t

theorem walkAll_iff (f : Update) (test : State → ℕ → Bool) (up : ℕ) (F : Forest) :
    walkAll f test up F = true ↔ ∀ z ∈ walk f up F, test z.1 z.2 = true := by
  induction F generalizing up with
  | nil => simp [walkAll,walk]
  | cons s x c t hc ht =>
    simp only [walkAll,walk,Bool.and_eq_true,hc,ht,List.forall_mem_cons,
      List.forall_mem_append,and_assoc]

variable {n : ℕ} (e : Site ≃ Fin n) (word : Fin n → ℕ)

def atSite (s : State) (v : ℕ) : Bool :=
  letI : Decidable (Contour.Boundary s.val) :=
    inferInstanceAs (Decidable (∀ w ∈ s.val, w.getLast? = some false))
  if b : Contour.Boundary s.val then decide (v = word (e ⟨s.val,s.property,b⟩)) else true

theorem atSite_iff (s : State) (v : ℕ) :
    atSite e word s v = true ↔ ∀ i, s = Scan.init e i → v = word i := by
  constructor
  · intro ok i hs
    subst s
    simpa [atSite,Scan.init,enter,(e.symm i).property.2] using ok
  intro h
  unfold atSite
  split
  · rename_i b
    let j : Site := ⟨s.val,s.property,b⟩
    exact decide_eq_true (h (e j) (by rw [Scan.init,e.symm_apply_apply]; rfl))
  rfl

variable (P : Plan) (T : Tree) (f : Update) (more : State → Bool)

def walkCheck : Bool :=
  let test := fun s v => atSite e word s v && more s
  test T.root P.root && walkAll f test P.root T.forest

theorem visited :
    walkCheck e word P T f more = true ↔
      ∀ z ∈ trace T (fun _ => P.root) f,
        (∀ i, z.1 = Scan.init e i → z.2 = word i) ∧ more z.1 = true := by
  simp only [walkCheck,Bool.and_eq_true,walkAll_iff,atSite_iff,trace,List.forall_mem_cons]

variable {B : Book} {T : Tree}

theorem checkpoint_of_walk (h : check B T = true)
    (ok : walkCheck e word P T f more = true) (i : Fin n) :
    checkpoint P e T f i (word i) = true := by
  have mem := (read_words P h f (Scan.init e i)).1
  have eq : words P h f (Scan.init e i) = word i :=
    ((visited e word P T f more).mp ok _ mem).1 i rfl
  rw [checkpoint,decide_eq_true_eq,← eq]
  exact mem

theorem walkCheck_iff (h : check B T = true) :
    walkCheck e word P T f more = true ↔
      (∀ i, checkpoint P e T f i (word i) = true) ∧ ∀ s ∈ order T, more s = true := by
  constructor
  · intro ok
    exact ⟨checkpoint_of_walk e word P f more h ok,fun s _ =>
      ((visited e word P T f more).mp ok _ (read_words P h f s).1).2⟩
  rintro ⟨cp,rest⟩
  apply (visited e word P T f more).mpr
  rintro ⟨s,v⟩ mem
  refine ⟨?_,rest s (cover h s)⟩
  change ∀ i, s = Scan.init e i → v = word i
  intro i eq
  subst s
  have read : words P h f (Scan.init e i) = v :=
    (traversal h (fun _ => P.root) f).choose_spec.2.1 _ mem
  exact read.symm.trans (checkpoint_eq P e h f i _ (cp i))

theorem exact_site (h : check B T = true) (ok : walkCheck e word P T f more = true)
    (i : Fin n) :
    let l := trace T (fun _ => P.root) f
    ∃! j : Fin l.length, (l.get j).1 = Scan.init e i ∧ (l.get j).2 = word i := by
  let l := trace T (fun _ => P.root) f
  have nd : (l.map Prod.fst).Nodup := by
    unfold l
    rw [trace_order]
    exact unique h
  have cp := checkpoint_of_walk e word P f more h ok i
  rw [checkpoint,decide_eq_true_eq] at cp
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp cp
  refine ⟨j,⟨congrArg Prod.fst hj,congrArg Prod.snd hj⟩,fun k hk => ?_⟩
  exact List.nodup_iff_injective_get.mp (List.Nodup.of_map _ nd) (show l.get k = l.get j from
    (show l.get k = (Scan.init e i,word i) from Prod.ext hk.1 hk.2).trans hj.symm)

end Fused
