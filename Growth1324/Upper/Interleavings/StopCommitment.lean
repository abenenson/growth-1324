import Growth1324.Upper.Interleavings.GapOrder

open Placement Contour StanleyWilf ScanHistory Floor
namespace Commitment

/-- A stop consumes the current root, even if its gap has no output.
The child forest is traversed before the return to the siblings. -/
inductive Arranged : Forest → Gaps → History → Prop
  | empty : Arranged .nil [] []
  | node {c r w xs ys a b} : Arranged c xs a → Arranged r ys b →
      Arranged (.node c r) (w :: (xs ++ ys)) (events w ++ a ++ .back :: b)

theorem empty {gs es} (a : Arranged .nil gs es) : es = [] := by
  cases a
  rfl

theorem scheduleAppend {xs : Gaps} {ks : List ℕ} (h : xs.length = ks.length)
    (ys : Gaps) (ls : List ℕ) :
    schedule (xs ++ ys) (ks ++ ls) = schedule xs ks ++ schedule ys ls := by
  induction xs generalizing ks with
  | nil =>
    cases ks with
    | nil => rfl
    | cons => simp at h
  | cons w xs ih =>
    cases ks with
    | nil => simp at h
    | cons k ks =>
      rw [List.cons_append,List.cons_append,schedule,schedule,ih (by simpa using h)]
      simp

def trailing (f : Forest) (k : ℕ) : History :=
  if f = .nil then [] else List.replicate k .back

theorem parseSchedule (f : Forest) (k : ℕ) {gs : Gaps}
    (h : gs.length = (f.word k).length) :
    ∃ es, Arranged f gs es ∧ schedule gs (f.word k) = es ++ trailing f k := by
  induction f generalizing k gs with
  | nil =>
    have e : gs = [] := List.length_eq_zero_iff.mp h
    subst gs
    exact ⟨[],.empty,rfl⟩
  | node c r ic ir =>
    let j := if r = Forest.nil then k+1 else 1
    cases gs with
    | nil => simp [Forest.word] at h
    | cons w ws =>
      have len : ws.length = (c.word j).length + (r.word k).length := by
        simpa [Forest.word,j] using h
      let m := (c.word j).length
      have l : (ws.take m).length = (c.word j).length := by simp [m,len]
      have t : (ws.drop m).length = (r.word k).length := by simp [m,len]
      obtain ⟨a,u,ha⟩ := ic j l
      obtain ⟨b,v,hb⟩ := ir k t
      have join := scheduleAppend l (ws.drop m) (r.word k)
      rw [List.take_append_drop,ha,hb] at join
      refine ⟨events w ++ a ++ .back :: b,?_,?_⟩
      · simpa only [List.take_append_drop] using Arranged.node (w := w) u v
      change schedule (w::ws) ((if c = Forest.nil then j else 0) ::
        (c.word j ++ r.word k)) = _
      rw [schedule,join]
      by_cases hc : c = Forest.nil
      · subst c
        have ea := empty u
        by_cases hr : r = Forest.nil
        · subst r
          simp [ea,empty v,j,trailing,List.replicate_succ]
        simp [ea,hr,j,trailing]
      by_cases hr : r = Forest.nil
      · subst r
        simp [hc,empty v,j,trailing,List.replicate_succ]
      simp [hc,hr,j,trailing]
/-- For an ordered mask the history traverses `f.mirror` with the gaps obtained by placing the tokens of `g`. -/
theorem arranged {f g : Forest} {s : Word} (h : Ordered f g s) :
    Arranged f.mirror (place s (tokens g)) (history f g s) := by
  have l := (Placement.recover h.2.2 h.2.1).2.2.trans h.1
  obtain ⟨es,a,e⟩ := parseSchedule _ _ l
  rw [history,e,show trailing f.mirror 0 = [] by simp [trailing]]
  simpa using a

def remaining (es : History) := (input es).count true

theorem budget {f g : Forest} {s : Word} (h : Ordered f g s) {p q : History}
    (cut : history f g s = p ++ q) :
    remaining p + remaining q = f.mirror.path.count true := by
  rw [← (readback h).2.2.1,cut,Crossing.inputAppend,List.count_append]
  rfl

theorem consumes (w : List ℕ) (es : History) :
    remaining (events w ++ es) = remaining es + 1 := by
  induction w with
  | nil => exact List.count_cons_self
  | cons t w ih => exact ih

theorem splitSize {c r : Forest} {w : List ℕ} {xs ys a b}
    (u : Arranged c xs a) (v : Arranged r ys b) :
    remaining (events w ++ a ++ .back :: b) = 1 + xs.length + ys.length := by
  have tally {f gs es} (p : Arranged f gs es) : remaining es = gs.length := by
    induction p with
    | empty => rfl
    | node _ _ ih jh =>
      rw [List.append_assoc,consumes,List.length_cons,List.length_append,← ih,← jh]
      unfold remaining
      rw [Crossing.inputAppend,List.count_append]
      rfl
  have h := tally (Arranged.node (w := w) u v)
  rw [h,List.length_cons,List.length_append]
  omega

end Commitment
