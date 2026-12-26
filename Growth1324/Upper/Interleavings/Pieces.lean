import Growth1324.Upper.Interleavings.StopCommitment

open Placement Commitment StanleyWilf ScanHistory Floor
noncomputable section
namespace Partition

abbrev Run (f : Forest) := {es : History // ∃ gs, Arranged f gs es}

theorem width {f gs es} (h : Arranged f gs es) (k : ℕ) :
    gs.length = (f.word k).length := by
  induction h generalizing k with
  | empty => rfl
  | node _ _ ih jh =>
    simp only [Forest.word,List.length_cons,List.length_append,← ih,← jh]

theorem fixed {f xs ys a b} (p : Arranged f xs a) (q : Arranged f ys b)
    (h : xs = ys) : a = b := by
  induction p generalizing ys b with
  | empty => exact (Commitment.empty q).symm
  | node u v ih jh =>
    cases q with
    | node s t =>
      obtain ⟨rfl,e⟩ := List.cons.inj h
      obtain ⟨l,r⟩ := List.append_inj e ((width u 0).trans (width s 0).symm)
      rw [ih s l,jh t r]

theorem actual {f gs es} (h : Arranged f gs es) :
    schedule gs (f.word 0) = es := by
  obtain ⟨u,p,e⟩ := parseSchedule f 0 (width h 0)
  simpa [trailing,fixed p h rfl] using e

theorem complete (f : Forest) {gs : Gaps} (h : gs.length = (f.word 0).length) :
    Arranged f gs (schedule gs (f.word 0)) := by
  obtain ⟨u,p,e⟩ := parseSchedule f 0 h
  rw [e,show trailing f 0 = [] by simp [trailing],List.append_nil]
  exact p

theorem recoverGaps {f gs es} (h : Arranged f gs es) :
    ∃! xs, Arranged f xs es := by
  refine ⟨gs,h,?_⟩
  intro xs q
  have a := projections (width h 0)
  have b := projections (width q 0)
  rw [actual h] at a
  rw [actual q] at b
  have eq := GapOrder.uniqueTokens (b.2.2.2.symm.trans a.2.2.2)
  rw [← GapOrder.unpaint xs,b.2.1.symm.trans a.2.1,eq,GapOrder.unpaint]

theorem gapCut {w v : List ℕ} {a b : History}
    (h : events w ++ a = events v ++ b) : w = v ∧ a = b := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨rfl,(List.cons.inj h).2⟩
    | cons => simp [events] at h
  | cons t w ih =>
    cases v with
    | nil => simp [events] at h
    | cons u v =>
      change Event.emit t :: (events w ++ a) = Event.emit u :: (events v ++ b) at h
      obtain ⟨rfl,e⟩ := ih (List.cons.inj h).2
      exact ⟨congrArg (· :: w) (Event.emit.inj (List.cons.inj h).1),e⟩

/-- The end of a fixed forest is unambiguous even ahead of an arbitrary suffix. -/
theorem cut {f xs ys a b} (p : Arranged f xs a) (q : Arranged f ys b)
    {s t : History} (h : a ++ s = b ++ t) : a = b ∧ s = t := by
  induction p generalizing ys b s t with
  | empty =>
    rw [Commitment.empty q] at h ⊢
    exact ⟨rfl,h⟩
  | node u v ih jh =>
    cases q with
    | node x y =>
      simp only [List.append_assoc,List.cons_append] at h
      obtain ⟨rfl,e⟩ := gapCut h
      obtain ⟨rfl,d⟩ := ih x e
      obtain ⟨rfl,g⟩ := jh y (List.cons.inj d).2
      exact ⟨rfl,g⟩

def blank : Run .nil := ⟨[],[],.empty⟩

def assemble {c r} (w : List ℕ) (x : Run c) (y : Run r) : Run (.node c r) :=
  ⟨events w ++ x.val ++ .back :: y.val, by
    obtain ⟨xs,u⟩ := x.property
    obtain ⟨ys,v⟩ := y.property
    exact ⟨_,.node u v⟩⟩
/-- A run on a node corresponds bijectively to its root gap, a child run and a sibling run. -/
def split (c r : Forest) : (List ℕ × Run c × Run r) ≃ Run (.node c r) :=
  Equiv.ofBijective (fun p ↦ assemble p.1 p.2.1 p.2.2) (by
    constructor
    · rintro ⟨w,x,y⟩ ⟨v,z,t⟩ h
      have e : events w ++ x.val ++ .back :: y.val =
          events v ++ z.val ++ .back :: t.val := congrArg Subtype.val h
      rw [List.append_assoc,List.append_assoc] at e
      obtain ⟨rfl,d⟩ := gapCut e
      obtain ⟨a,b⟩ := cut x.property.choose_spec z.property.choose_spec d
      exact Prod.ext rfl (Prod.ext (Subtype.ext a) (Subtype.ext (List.cons.inj b).2))
    · rintro ⟨_,_,h⟩
      cases h with
      | node u v => exact ⟨(_,⟨_,_,u⟩,⟨_,_,v⟩),rfl⟩)

theorem consumesRoot {c r} (w : List ℕ) (x : Run c) (y : Run r) :
    remaining (assemble w x y).val = 1 + (c.word 0).length + (r.word 0).length := by
  obtain ⟨_,u⟩ := x.property
  obtain ⟨_,v⟩ := y.property
  rw [← width u 0,← width v 0]
  exact splitSize (w := w) u v

end Partition
