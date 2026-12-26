module
prelude
public import Growth1324.Upper.Keys.Masks.MaskClosure

@[expose] public section
namespace Graph.Binding.Mask

/-- Reachability with the incoming reserve retained. The next choice is independent
of that reserve, just as in the concrete stop semantics. -/
inductive Visit : Key → Nat → Prop where
  | root {w k} (hw : rootKey w = some k) : Visit k 0
  | step {k t i s} (prev : Visit k i) (r : Fin 8)
      (e : stop k r.val = .go t s) : Visit t s

variable {d : Tables} {p : Plan} {strict : Bool} {k t : Key} {w : Word}
  {b s i l : Nat} {r : Fin 8}

theorem visit_reach (h : Visit k i) : Reach roots k := by
  induction h with
  | root hw => exact .start (root_mem.mpr ⟨_,hw⟩)
  | step _ a e ih => exact .advance ih a e

theorem reach_iff : Reach roots k ↔ ∃ i, Visit k i := by
  constructor
  · intro h
    induction h with
    | start hm =>
      obtain ⟨_,hw⟩ := root_mem.mp hm
      exact ⟨0,.root hw⟩
    | advance _ a e ih =>
      obtain ⟨_,prev⟩ := ih
      exact ⟨_,.step prev a e⟩
  · rintro ⟨_,hv⟩
    exact visit_reach hv

/-- Each actual choice has both its stored code and the matching demand.
The terminal case has no outgoing address or successor mask. -/
def Covered (d : Tables) (p : Plan) (strict : Bool) (k : Key) (r : Fin 8) : Prop :=
  let b := Bv d (rank k)
  Tv d b r = some (Binding.code d (stop k r.val)) ∧
  match stop k r.val with
  | .done u => u = k.label ∧ size k = 1 ∧ Ended p (p.coarse b) u
  | .go v j => Valid v ∧ size v + 1 = size k ∧ HasBlock d (rank v) ∧
      Required p (p.coarse b) (Bv d (rank v)) j ∧ (strict = true → Bv d (rank v) < b)

theorem all_eight (h : verify d p strict = true) (hk : Valid k) (a : Fin 8) :
    Covered d p strict k a := by
  obtain ⟨g,_,m⟩ := split_checks h
  have hb := (global_sound g k hk).1.2.2
  have e := binding g hk a
  refine ⟨e,?_⟩
  cases eq : stop k a.val with
  | done u =>
    rw [eq,Binding.code] at e
    obtain ⟨hu,hs⟩ := (terminal hk a).mp eq
    exact ⟨hu,hs,terminal_used m hb e⟩
  | go v j =>
    rw [eq,Binding.code] at e
    obtain ⟨hv,hj,_⟩ := next_valid hk a eq
    exact ⟨hv,next_size hk a eq,(global_sound g v hv).1,mask_closed m hb hj e⟩

theorem successor (h : verify d p strict = true) (hk : Valid k)
    (e : stop k r.val = .go t s) :
    Tv d (Bv d (rank k)) r = some (jump (Bv d (rank t)) s) ∧
    Valid t ∧ size t + 1 = size k ∧ HasBlock d (rank t) ∧
    Required p (p.coarse (Bv d (rank k))) (Bv d (rank t)) s ∧
      (strict = true → Bv d (rank t) < Bv d (rank k)) := by
  have ok := all_eight h hk r
  unfold Covered at ok
  rw [e] at ok
  exact ok

theorem ending (h : verify d p strict = true) (hk : Valid k)
    (e : stop k r.val = .done l) :
    Tv d (Bv d (rank k)) r = some (finish l) ∧
    l = k.label ∧ size k = 1 ∧ Ended p (p.coarse (Bv d (rank k))) l := by
  have ok := all_eight h hk r
  unfold Covered at ok
  rw [e] at ok
  exact ok

theorem visit_used (h : verify d p strict = true) (hv : Visit k i) :
    Valid k ∧ HasBlock d (rank k) ∧ Used p (Bv d (rank k)) i := by
  cases hv with
  | root hw =>
    obtain ⟨hb,hu,_⟩ := roots_used (split_checks h).2.1 hw
    exact ⟨root_valid hw,hb,hu⟩
  | step prev a e =>
    obtain ⟨_,ht,_,hb,req,_⟩ := successor h (reach_valid (visit_reach prev)) (r := a) e
    exact ⟨ht,hb,req.1⟩

theorem reachable (h : verify d p strict = true) (hk : Reach roots k) :
    Valid k ∧ HasBlock d (rank k) ∧
    (∃ i, Visit k i ∧ Used p (Bv d (rank k)) i) ∧ ∀ a, Covered d p strict k a := by
  obtain ⟨i,hv⟩ := reach_iff.mp hk
  obtain ⟨v,hb,hu⟩ := visit_used h hv
  exact ⟨v,hb,⟨i,hv,hu⟩,all_eight h v⟩

/-- The reserve guard prevents an overflowing digit from carrying into the next block.
Even when keys alias, each key has its own concrete successor. -/
theorem recover (h : verify d p strict = true) (hk : Valid k) (hs : s < 8)
    (e : Tv d (Bv d (rank k)) r = some (jump b s)) :
    Required p (p.coarse (Bv d (rank k))) b s ∧
      ∃ v, stop k r.val = .go v s ∧ Valid v ∧ d.blocks (rank v) = some b ∧
        b < 392348 ∧ size v + 1 = size k := by
  obtain ⟨g,_,m⟩ := split_checks h
  exact ⟨(mask_closed m (global_sound g k hk).1.2.2 hs e).1,(jump_iff g hk r hs).mp e⟩

theorem alias_used (h : verify d p strict = true) (hv : Visit k i) (ht : Valid t)
    (same : Bv d (rank k) = Bv d (rank t)) :
    Used p (Bv d (rank t)) i ∧
    ∀ a : Fin 8, Binding.code d (stop k a.val) = Binding.code d (stop t a.val) := by
  obtain ⟨hk,_,hu⟩ := visit_used h hv
  rw [same] at hu
  exact ⟨hu,consistent (split_checks h).1 hk ht same⟩

end Graph.Binding.Mask
