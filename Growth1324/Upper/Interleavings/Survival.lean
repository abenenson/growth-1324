import Growth1324.Upper.Interleavings.InputLevels

open Placement Frames Contour Floor Crossing Levels Scan StanleyWilf
namespace Survival

theorem finish {p es : History} {n ns} (live : Live p n ns) (shape : Aligned es)
    (fi : Complete (input (p ++ es))) (go : Complete (output (p ++ es)))
    (avoid : ¬ Cross (input (p ++ es)) (output (p ++ es)) (source (p ++ es))) :
    TrueRun (n::ns) es [0] := by
  induction shape generalizing p n ns with
  | nil =>
    rw [List.append_nil] at fi go
    obtain ⟨rfl,rfl⟩ := finalCounts live fi go
    exact .nil
  | stop _ ih =>
    apply TrueRun.stop
    apply ih (stepStop live) <;> simpa only [List.append_assoc,List.singleton_append]
  | emit next _ ih =>
    have pos := Levels.positive live next go avoid
    apply TrueRun.emit pos
    apply ih (stepEmit live pos) <;> simpa only [List.append_assoc,List.singleton_append]
  | back _ ih =>
    have h := hasParent live fi
    cases ns with
    | nil => contradiction
    | cons k ks =>
      apply TrueRun.back
      apply ih (stepBack live) <;> simpa only [List.append_assoc,List.singleton_append]

variable {f g : Forest} {s : Word}

theorem exactRun (h : Legal f g s) : TrueRun [0] (history f g s) [0] := by
  obtain ⟨a,b,c,d⟩ := readback h.1
  apply finish Levels.start a
  · rw [List.nil_append,c]; exact balanced _
  · rw [List.nil_append,d]; exact balanced _
  rw [List.nil_append,b,c,d]
  exact h.2

theorem capped (h : Legal f g s) :
    ∃ r, Allowed [0] (history f g s) [r] ∧ (r = 0 ∨ r = 7) := by
  obtain ⟨rs,a,b⟩ := simulate (exactRun h) (rs := [0]) (.cons (Or.inr rfl) .nil)
  cases b with
  | cons x y =>
    cases y
    refine ⟨_,a,?_⟩
    rcases x with e | e
    · exact Or.inr (Fin.ext e)
    exact Or.inl (Fin.ext e)

theorem free (h : Legal f g s) : Allowed [7] (history f g s) [7] := by
  obtain ⟨rs,a,b⟩ := simulate (exactRun h) (rs := [7]) (.cons (Or.inl rfl) .nil)
  have e := Invariant.outer a rfl
  cases b with
  | cons _ y =>
    cases y
    cases Option.some.inj e
    exact a
/-- For a legal interleaving, execution from either `[0]` or `[7]` gives the history probability. -/
theorem payment (h : Legal f g s) {n} (e : Site ≃ Fin n) (b : Bias) (α : ℚ) (i : Fin n) :
    Bridge.execute e b α (history f g s) [0] i = probability e b α (history f g s) i ∧
    Bridge.execute e b α (history f g s) [7] i = probability e b α (history f g s) i :=
  ⟨Bridge.trace e b α (capped h).choose_spec.1 i,Bridge.trace e b α (free h) i⟩

/-- Both endpoints are recovered even when the two forest parameters vary. -/
theorem uniqueSource {f' g' s'} (a : Ordered f g s) (b : Ordered f' g' s')
    (e : history f g s = history f' g' s') : f = f' ∧ g = g' ∧ s = s' := by
  obtain ⟨_,sa,fa,ga⟩ := readback a
  obtain ⟨_,sb,fb,gb⟩ := readback b
  rw [e,sb] at sa
  rw [e,fb] at fa
  rw [e,gb] at ga
  have inv (u v : Forest) (k : v.mirror.path = u.mirror.path) : u = v := by
    simpa using congrArg (fun w ↦ (Forest.parse w).mirror) k.symm
  exact ⟨inv _ _ fa,inv _ _ ga,sa.symm⟩

/-- Split the actual run without assuming that the prefix is a complete list. -/
theorem splitRun {p q : History} {x z} (run : TrueRun x (p ++ q) z) :
    ∃ y, TrueRun x p y ∧ TrueRun y q z := by
  induction p generalizing x with
  | nil => exact ⟨_,.nil,run⟩
  | cons e p ih =>
    rw [List.cons_append] at run
    cases run with
    | emit h t =>
      obtain ⟨_,r,s⟩ := ih t
      exact ⟨_,.emit h r,s⟩
    | stop t =>
      obtain ⟨_,r,s⟩ := ih t
      exact ⟨_,.stop r,s⟩
    | back t =>
      obtain ⟨_,r,s⟩ := ih t
      exact ⟨_,.back r,s⟩

theorem follow {es ns z} (run : TrueRun ns es z) (p : History)
    (init : ∃ n l, ns = n::l ∧ Live p n l) :
    ∃ m ms, z = m::ms ∧ Live (p ++ es) m ms := by
  induction run generalizing p with
  | nil => simpa using init
  | emit a _ ih =>
    obtain ⟨_,_,e,l⟩ := init
    cases e
    simpa only [List.append_assoc,List.singleton_append] using
      ih _ ⟨_,_,rfl,stepEmit l a⟩
  | stop _ ih =>
    obtain ⟨_,_,e,l⟩ := init
    cases e
    simpa only [List.append_assoc,List.singleton_append] using
      ih _ ⟨_,_,rfl,stepStop l⟩
  | back _ ih =>
    obtain ⟨_,_,e,l⟩ := init
    cases e
    simpa only [List.append_assoc,List.singleton_append] using
      ih _ ⟨_,_,rfl,stepBack l⟩

/-- At every event cut, all exact entries count the corresponding pieces
of the full frame stack. Unsaturated capped entries are exact as well. -/
theorem atCut (h : Legal f g s) {p q : History} (cut : history f g s = p ++ q)
    {r : R} (initial : Tracks 0 r) :
    ∃ ss rs, Segments p ss ∧ ss.flatten = Sites.readWord [] (output p) ∧
      TrueRun [0] p (ss.map List.length) ∧ TrueRun (ss.map List.length) q [0] ∧
      Allowed [r] p rs ∧ List.Forall₂ Tracks (ss.map List.length) rs ∧
      ∃ z, Allowed rs q z := by
  have run := exactRun h
  rw [cut] at run
  obtain ⟨ns,a,b⟩ := splitRun run
  obtain ⟨n,l,e,live⟩ := follow a [] ⟨_,_,rfl,Levels.start⟩
  change Live p n l at live
  obtain ⟨ss,u,v,w⟩ := partition live
  obtain ⟨rs,m,k⟩ := simulate a (.cons initial .nil)
  obtain ⟨z,y,_⟩ := simulate b k
  refine ⟨ss,rs,u,v,?_⟩
  rw [w,← e]
  exact ⟨a,b,m,k,z,y⟩

theorem completeContour (h : Ordered f g s) (P : Word → ℕ) :
    ∃ children, ForestScan.Forest g.mirror.path children ∧
      ForestScan.finalStack [] (output (history f g s)) = [] ∧
      ForestScan.bill P [] (output (history f g s)) =
        (children.map (fun u ↦ P (Ledger.code u))).sum := by
  obtain ⟨xs,b⟩ := balanced g.mirror
  rw [(readback h).2.2.2]
  exact ⟨xs,b,ForestScan.once P b⟩

end Survival
