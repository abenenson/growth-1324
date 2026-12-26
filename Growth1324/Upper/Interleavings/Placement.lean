import Growth1324.Upper.Gaps.Events
import Growth1324.Shared.Forest

open Contour Floor ScanHistory StanleyWilf
namespace Placement

abbrev Gaps := List (List ℕ)
abbrev History := List Event

def block (t : ℕ) : Word := List.replicate t true ++ [false]
def tokens (g : Forest) := (g.word 0).reverse

theorem decomposes (g : Forest) : (tokens g).flatMap block = g.mirror.path := by
  have h : (g.word 0).flatMap Forest.expand = g.path := by simp [Forest.expand_word]
  rw [Forest.path_mirror, ← h, List.reverse_flatMap, List.map_flatMap]
  unfold tokens
  apply congrArg (fun u : ℕ → Word ↦ (g.word 0).reverse.flatMap u)
  funext k
  simp [Forest.expand,block]

theorem preorder (f : Forest) : (f.mirror.word 0).flatMap Forest.expand = f.mirror.path := by
  simp [Forest.expand_word]

theorem balanced (g : Forest) : ∃ xs, ForestScan.Forest g.path xs := by
  induction g with
  | nil => exact ⟨[],.empty⟩
  | node c r ic ir =>
    obtain ⟨_,a⟩ := ic
    obtain ⟨_,b⟩ := ir
    exact ⟨_,.tree a b⟩

/-- True takes the next earlier-layer vertex, false the next later-layer vertex. -/
def Ends (s : Word) := s = [] ∨ s.getLast? = some true

def Ordered (f g : Forest) (s : Word) :=
  s.count true = (f.mirror.word 0).length ∧
  s.count false = (tokens g).length ∧ Ends s

def paint (gs : Gaps) : Word :=
  gs.flatMap fun w ↦ List.replicate w.length false ++ [true]

def place : Word → List ℕ → Gaps
  | [], _ => []
  | true :: s, ts => [] :: place s ts
  | false :: s, t :: ts =>
    let l := place s ts
    (t :: l.headD []) :: l.tail
  | false :: _, [] => []

theorem recover {s : Word} {ts : List ℕ} (h : Ends s) (len : s.count false = ts.length) :
    paint (place s ts) = s ∧ (place s ts).flatten = ts ∧
    (place s ts).length = s.count true := by
  induction s generalizing ts with
  | nil =>
    have t : ts = [] := List.length_eq_zero_iff.mp len.symm
    subst ts
    exact ⟨rfl,rfl,rfl⟩
  | cons b s ih =>
    have tail : Ends s := by
      cases s with
      | nil => exact Or.inl rfl
      | cons => exact Or.inr (h.resolve_left (by simp))
    cases b with
    | true =>
      obtain ⟨a,c,d⟩ := ih tail (ts := ts) (by simpa using len)
      simp [place,paint] at a ⊢
      exact ⟨a,c,d⟩
    | false =>
      cases ts with
      | nil => simp at len
      | cons t ts =>
        obtain ⟨a,c,d⟩ := ih tail (ts := ts) (by simpa using len)
        cases e : place s ts with
        | nil =>
          rw [e] at a
          have z : s = [] := a.symm
          simp [z,Ends] at h
        | cons w l =>
          rw [e] at a c d
          simp [place,e,paint,List.replicate_succ] at a ⊢
          exact ⟨a,c,d⟩

theorem gapInjection (f g : Forest) :
    Function.Injective (fun s : {s // Ordered f g s} ↦ place s.val (tokens g)) := by
  intro a b h
  exact Subtype.ext ((recover a.property.2.2 a.property.2.1).1.symm.trans
    ((congrArg paint h).trans (recover b.property.2.2 b.property.2.1).1))

def source (es : History) : Word := es.flatMap fun
  | .emit _ => [false]
  | .stop => [true]
  | .back => []

def input (es : History) : Word := es.flatMap fun
  | .emit _ => []
  | .stop => [true]
  | .back => [false]

def output (es : History) : Word := es.flatMap fun
  | .emit t => block t
  | _ => []

def schedule : Gaps → List ℕ → History
  | w::ws, k::ks => events w ++ List.replicate k .back ++ schedule ws ks
  | _, _ => []

/-- Every close has a following vertex before any return. -/
inductive Aligned : History → Prop
  | nil : Aligned []
  | stop {es} : Aligned es → Aligned (.stop::es)
  | back {es} : Aligned es → Aligned (.back::es)
  | emit {es t} : (input es).head? = some true → Aligned es → Aligned (.emit t::es)

theorem gap (w : List ℕ) (k : ℕ) (es : History) (h : Aligned es) :
    Aligned (events w ++ List.replicate k .back ++ es) ∧
    source (events w ++ List.replicate k .back ++ es) =
      List.replicate w.length false ++ true :: source es ∧
    input (events w ++ List.replicate k .back ++ es) = Forest.expand k ++ input es ∧
    output (events w ++ List.replicate k .back ++ es) = w.flatMap block ++ output es := by
  induction w with
  | nil =>
    have a : Aligned (List.replicate k .back ++ es) := by
      induction k with
      | zero => exact h
      | succ k ih => rw [List.replicate_succ]; exact .back ih
    refine ⟨.stop a, ?_⟩
    simp [events,source,input,output,Forest.expand,List.flatMap_replicate]
  | cons t w ih =>
    obtain ⟨a,b,c,d⟩ := ih
    rw [show events (t::w) = .emit t :: events w from rfl,List.cons_append,List.cons_append]
    refine ⟨.emit (congrArg List.head? c) a, ?_⟩
    change false :: source _ = _ ∧ input (events w ++ List.replicate k .back ++ es) = _ ∧
      block t ++ output _ = _
    rw [b,c,d,List.length_cons,List.replicate_succ,List.flatMap_cons,List.append_assoc]
    exact ⟨rfl,rfl,rfl⟩

theorem projections {gs : Gaps} {ks : List ℕ} (h : gs.length = ks.length) :
    Aligned (schedule gs ks) ∧ source (schedule gs ks) = paint gs ∧
    input (schedule gs ks) = ks.flatMap Forest.expand ∧
    output (schedule gs ks) = gs.flatten.flatMap block := by
  induction gs generalizing ks with
  | nil =>
    cases ks with
    | nil => exact ⟨.nil,rfl,rfl,rfl⟩
    | cons => simp at h
  | cons w ws ih =>
    cases ks with
    | nil => simp at h
    | cons k ks =>
      obtain ⟨a,b,c,d⟩ := ih (ks := ks) (by simpa using h)
      obtain ⟨x,y,z,t⟩ := gap w k _ a
      rw [schedule,y,z,t,b,c,d]
      exact ⟨x,by simp [paint],rfl,by simp⟩

def history (f g : Forest) (s : Word) :=
  schedule (place s (tokens g)) (f.mirror.word 0)

theorem readback {f g : Forest} {s : Word} (h : Ordered f g s) :
    Aligned (history f g s) ∧ source (history f g s) = s ∧
    input (history f g s) = f.mirror.path ∧ output (history f g s) = g.mirror.path := by
  obtain ⟨p,q,r⟩ := recover h.2.2 h.2.1
  obtain ⟨a,b,c,d⟩ := projections (r.trans h.1)
  rw [q,decomposes] at d
  exact ⟨a,b.trans p,c.trans (preorder f),d⟩

theorem faithfulHistory (f g : Forest) :
    Function.Injective (fun s : {s // Ordered f g s} ↦ history f g s.val) := by
  intro a b h
  exact Subtype.ext ((readback a.property).2.1.symm.trans
    ((congrArg source h).trans (readback b.property).2.1))

theorem counts (es : History) :
    (source es).count true = (input es).count true ∧
    (source es).count false = (output es).count false := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨a,b⟩ := ih
    cases e <;> simp [source,input,output,block,List.count_replicate] at a b ⊢ <;> omega

theorem boundary (es : History) : output es = [] ∨ (output es).getLast? = some false := by
  induction es using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton es e ih =>
    cases e with
    | back | stop => simpa [output] using ih
    | emit => right; simp [output,block,← List.append_assoc]

end Placement
