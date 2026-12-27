import Tests.Paper.Definitions

/-! # Section 3.3, Lemma 7, the history of an interleaving survives

A history is a list of events. The event `emit t` writes a token with t opening brackets and one
closing bracket, `stop` passes the next vertex of F, and `back` stands after the last descendant of
a vertex.

`Floor.TrueRun` is the exact rule of Section 3.1. It keeps a list of reserves, one for each vertex
that still freezes brackets, and one for the outermost level. A token with t opening brackets needs
n + t > 0 for the current reserve n. After `stop` the reserve starts again at 0, and after `back`
the two reserves are added. `Floor.Allowed` is the same rule for the record in {0,…,7}. -/

namespace PaperUpper
open Floor (TrueRun Allowed)

/-- The interleavings that A(F,G) counts. The library stores the mirror images of both forests. -/
abbrev Interleaving (F G : StanleyWilf.Forest) := Charge.Fiber F.mirror G.mirror

theorem interleavings_card (F G : StanleyWilf.Forest) : A F G = Nat.card (Interleaving F G) := rfl

/-- The history of an interleaving: the tokens of the word of G, in their order, in the gaps
of F. -/
def historyOf {F G : StanleyWilf.Forest} (z : Interleaving F G) : Placement.History :=
  SourceOrder.run z.val.val

/-- A larger supply at the start does not change a run that survives. -/
private theorem raise (n : ℕ) {s z : List ℕ} {es : List Floor.Event} (run : TrueRun s es z) :
    ∀ p m, s = p ++ [m] → ∃ q k, z = q ++ [k] ∧ TrueRun (p ++ [m+n]) es (q ++ [k+n]) := by
  induction run with
  | nil => exact fun p m h ↦ ⟨p,m,h,.nil⟩
  | @emit s k t es z pos _ ih =>
    intro p m h
    cases p with
    | nil =>
      obtain ⟨u,v⟩ := List.cons.inj h
      obtain ⟨q,l,hz,r⟩ := ih [] (k+t-1) (congrArg (List.cons (k+t-1)) v)
      refine ⟨q,l,hz,?_⟩
      have e : m+n+t-1 = k+t-1+n := by omega
      change TrueRun [m+n] _ _
      exact TrueRun.emit (by omega) (by rw [e]; exact r)
    | cons c p =>
      obtain ⟨u,v⟩ := List.cons.inj h
      obtain ⟨q,l,hz,r⟩ := ih ((k+t-1)::p) m (congrArg (List.cons (k+t-1)) v)
      refine ⟨q,l,hz,?_⟩
      rw [← u]
      exact TrueRun.emit pos r
  | @stop s k es z _ ih =>
    intro p m h
    obtain ⟨q,l,hz,r⟩ := ih (0::p) m (congrArg (List.cons 0) h)
    refine ⟨q,l,hz,?_⟩
    cases p with
    | nil => exact TrueRun.stop r
    | cons c p => exact TrueRun.stop r
  | @back s k j es z _ ih =>
    intro p m h
    cases p with
    | nil =>
      have v := (List.cons.inj h).2
      cases v
    | cons c p =>
      obtain ⟨u,h⟩ := List.cons.inj h
      cases p with
      | nil =>
        obtain ⟨v,w⟩ := List.cons.inj h
        obtain ⟨q,l,hz,r⟩ := ih [] (k+j) (congrArg (List.cons (k+j)) w)
        refine ⟨q,l,hz,?_⟩
        have e : m+n+c = k+j+n := by omega
        change TrueRun [c,m+n] _ _
        exact TrueRun.back (by rw [e]; exact r)
      | cons d p =>
        obtain ⟨v,w⟩ := List.cons.inj h
        obtain ⟨q,l,hz,r⟩ := ih ((k+j)::p) m (congrArg (List.cons (k+j)) w)
        refine ⟨q,l,hz,?_⟩
        rw [← u,← v]
        exact TrueRun.back r

/-- Lemma 7. Every interleaving counted by A(F,G) gives a history that survives.

The first three parts say that this is the history of the interleaving. It reads the word of F, its
tokens form the word of G, and it has the vertices of F and G in the order of the interleaving,
where `true` is a vertex of F. The fourth part is survival under the exact rule. The supply of open
brackets at the start is unlimited on the page. Here it is any number n, and all of it is left at
the end. The last part is survival in the record, which starts at 7. -/
theorem lemma7 {F G : StanleyWilf.Forest} (z : Interleaving F G) :
    Placement.input (historyOf z) = F.path ∧ Placement.output (historyOf z) = G.path ∧
    Placement.source (historyOf z) = z.val.val.mask ∧
    (∀ n : ℕ, TrueRun [n] (historyOf z) [n]) ∧ Allowed [7] (historyOf z) [7] := by
  have hf : z.val.val.first.mirror = F := by
    rw [z.val.property,StanleyWilf.Forest.mirror_mirror]
  have hg : z.val.val.second.mirror = G := by
    rw [z.property,StanleyWilf.Forest.mirror_mirror]
  obtain ⟨_,order,reads,writes⟩ := Placement.readback z.val.val.order
  obtain ⟨run,recorded,_⟩ := SourceOrder.survive z.val.val
  refine ⟨reads.trans (congrArg StanleyWilf.Forest.path hf),
    writes.trans (congrArg StanleyWilf.Forest.path hg),order,fun n ↦ ?_,recorded⟩
  obtain ⟨q,k,e,r⟩ := raise n run [] 0 rfl
  cases q with
  | nil =>
    have zero : 0 = k := (List.cons.inj e).1
    subst zero
    rw [Nat.zero_add] at r
    exact r
  | cons c q =>
    have len := congrArg List.length e
    simp only [List.length_append,List.length_cons,List.length_nil] at len
    omega

/-- info: 'PaperUpper.interleavings_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms interleavings_card
/-- info: 'PaperUpper.lemma7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma7

end PaperUpper
