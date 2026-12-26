import Growth1324.Upper.Interleavings.CrossingRule

open Placement Frames Contour Floor Crossing Sites ForestScan
namespace Levels

/-- Cut at the unmatched input openings, most recent first. The suffix
on each level has completed its input trees but can have pending output. -/
inductive Live : History → ℕ → List ℕ → Prop
  | root {p n} : Complete (input p) → Depth (output p) n → Live p n []
  | child {a b m ms n} : Live a m ms → Complete (input b) → Depth (output b) n →
      Live (a ++ .stop :: b) n (m::ms)

theorem start : Live [] 0 [] := .root nil (.base nil)

theorem depths {p n ns} (h : Live p n ns) :
    Depth (input p) ns.length ∧ Depth (output p) (n + ns.sum) := by
  induction h with
  | root a b => exact ⟨.base a,by simpa using b⟩
  | @child a b m ms n _ u v ih =>
    rw [inputAppend,outputAppend,List.length_cons,List.sum_cons]
    refine ⟨.up ih.1 u,?_⟩
    rw [Nat.add_comm n]
    exact merge ih.2 v

/-- Exact provenance of the stack segments. At a freeze, old segments
continue to accumulate letters, but no old frame can disappear. -/
inductive Segments : History → List Stack → Prop
  | root {p} : Complete (input p) → Segments p [readWord [] (output p)]
  | child {a b ss} : Segments a ss → Complete (input b) →
    Segments (a ++ .stop :: b)
      (readWord [] (output b) :: ss.map (fun s ↦ extendAll s (output b)))

theorem extendSegments (ss : List Stack) (w : Word) :
    (ss.map (fun s ↦ extendAll s w)).flatten = extendAll ss.flatten w := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons,List.flatten_cons,ih,List.flatten_cons]
    exact List.map_append.symm

theorem partition {p n ns} (h : Live p n ns) :
    ∃ ss, Segments p ss ∧ ss.flatten = readWord [] (output p) ∧
      ss.map List.length = n :: ns := by
  induction h with
  | root a b =>
    exact ⟨_,.root a,by simp,by simp [(actual b []).1]⟩
  | @child a b m ms n _ u v ih =>
    obtain ⟨ss,k,f,l⟩ := ih
    refine ⟨_,.child k u,?_,?_⟩
    · rw [List.flatten_cons,extendSegments,f,outputAppend]
      change _ = readWord [] (output a ++ output b)
      rw [appendWord,(actual v (readWord [] (output a))).2]
    rw [List.map_cons,(actual v []).1,List.map_map]
    simp [Function.comp_def,extendAll,l]

theorem segment {p n ns k t} (h : Live p n ns) (u : Complete (input t))
    (v : ∀ w, Depth w n → Depth (w ++ output t) k) : Live (p ++ t) k ns := by
  cases h with
  | root a b =>
    apply Live.root
    · rw [inputAppend]
      exact cat a u
    rw [outputAppend]
    exact v _ b
  | child r a b =>
    rw [List.append_assoc,List.cons_append]
    apply Live.child r
    · rw [inputAppend]
      exact cat a u
    rw [outputAppend]
    exact v _ b

theorem stepEmit {p n ns t} (h : Live p n ns) (a : 0 < n+t) :
    Live (p ++ [.emit t]) (n+t-1) ns := by
  apply segment h (show Complete (input [.emit t]) from nil)
  intro w d
  change Depth (w ++ (block t ++ [])) _
  rw [List.append_nil]
  exact emit d a

theorem stepStop {p n ns} (h : Live p n ns) :
    Live (p ++ [.stop]) 0 (n::ns) :=
  .child h nil (.base nil)

theorem stepBack {p m n ns} (h : Live p m (n::ns)) :
    Live (p ++ [.back]) (n+m) ns := by
  cases h with
  | @child a b _ _ _ r u v =>
    rw [List.append_assoc,List.cons_append]
    apply segment r
    · change Complete (true :: input (b ++ [.back]))
      rw [inputAppend]
      exact tree u nil
    intro w d
    change Depth (w ++ output (b ++ [.back])) _
    rw [outputAppend,show output [.back] = [] from rfl,List.append_nil]
    exact merge d v

/-- A close at zero would either underflow the whole forest or cross a
frozen input vertex. The root case needs no avoidance hypothesis. -/
theorem positive {p c n ns t} (h : Live p n ns) (next : (input c).head? = some true)
    (out : Complete (output (p ++ .emit t :: c)))
    (legal : ¬ Cross (input (p ++ .emit t :: c)) (output (p ++ .emit t :: c))
      (source (p ++ .emit t :: c))) : 0 < n+t := by
  by_contra bad
  obtain ⟨rfl,rfl⟩ : n = 0 ∧ t = 0 := by omega
  cases h with
  | root _ v =>
    rw [outputAppend] at out
    exact noBare out (finished v)
  | child r u v =>
    rw [List.append_assoc,List.cons_append] at out legal
    exact legal (violation (depths r).2 u (finished v) next out)

theorem hasParent {p c n ns} (h : Live p n ns)
    (u : Complete (input (p ++ .back :: c))) : ns ≠ [] := by
  intro e
  subst ns
  rw [inputAppend] at u
  exact noBare u (finished (depths h).1)

theorem finalCounts {p n ns} (h : Live p n ns)
    (u : Complete (input p)) (v : Complete (output p)) : n = 0 ∧ ns = [] := by
  obtain ⟨a,b⟩ := depths h
  have e := List.length_eq_zero_iff.mp (zero a u)
  exact ⟨by simpa [e] using zero b v,e⟩

end Levels
