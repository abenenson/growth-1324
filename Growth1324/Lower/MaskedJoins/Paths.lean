module

public import Growth1324.Lower.MaskedJoins.Pivot

@[expose] public section

namespace Growth1324.Lower.MaskedJoins.Automaton
open BlockRenewal
open scoped ENNReal
noncomputable section
variable {B : Library}

inductive State (B : Library)
  | pre (P : List B.shape)
  | post (x : B.shape) (S : List B.shape)

def ending : List B.shape → State B
  | [] => .pre []
  | x::S => .post x S

/-- Paths ending at zero, read from the indicated state.
An unpaid prefix can only grow, an unpaid suffix can only shrink. -/
inductive Path : State B → List (Token B) → Prop
  | done : Path (.pre []) []
  | advance {P x w} : vertices B (P ++ [x]) ≤ B.m / 2 →
      Path (.pre (P ++ [x])) w → Path (.pre P) ((x,none)::w)
  | pivot {P x S w} (i : Index B) : i.val = P ++ x::S → Pivot B 0 P x S →
      Path (ending S) w → Path (.pre P) ((x,some i)::w)
  | remove {x S w} : Path (ending S) w → Path (.post x S) ((x,none)::w)

def Parsed (B : Library) (q : State B) (w : List (Token B)) : Prop :=
  match q with
  | .pre P => ∃ J, free P ++ w = stream J
  | .post a S => ∃ J, w = free (a::S) ++ stream J

theorem decode_end {S : List B.shape} {w : List (Token B)} (h : Parsed B (ending S) w) :
    ∃ J, w = free S ++ stream J := by
  cases S <;> exact h

theorem parsed {q : State B} {w : List (Token B)} (h : Path q w) : Parsed B q w := by
  induction h with
  | done => exact ⟨[],rfl⟩
  | @advance P x w _ _ ih =>
    obtain ⟨J,e⟩ := ih
    exact ⟨J,by simpa [free] using e⟩
  | @pivot P x S w i f g _ ih =>
    obtain ⟨J,rfl⟩ := decode_end ih
    refine ⟨i::J,?_⟩
    change _ = block i ++ stream J
    rw [block,Classical.choose_spec (encoded i) P x S f g,encode]
    simp
  | @remove x S w _ ih =>
    obtain ⟨J,rfl⟩ := decode_end ih
    exact ⟨J,rfl⟩

theorem backward (P Q : List B.shape) (w : List (Token B))
    (le : vertices B (P ++ Q) ≤ B.m/2) (h : Path (.pre (P ++ Q)) w) :
    Path (.pre P) (free Q ++ w) := by
  induction Q generalizing P with
  | nil => simpa [free] using h
  | cons x Q ih =>
    have eq : P ++ x::Q = (P ++ [x]) ++ Q := by simp
    rw [eq] at le h
    apply Path.advance
    · rw [weight_append] at le
      omega
    · exact ih _ le h

theorem forward (S : List B.shape) {w : List (Token B)} (h : Path (.pre []) w) :
    Path (ending S) (free S ++ w) := by
  induction S with
  | nil => exact h
  | cons x S ih => exact .remove ih

theorem accepts (J : List (Index B)) : Path (.pre []) (stream J) := by
  induction J with
  | nil => exact .done
  | cons i J ih =>
    obtain ⟨P,x,S,e,h⟩ := pivot_exists 0 (Nat.zero_le _) i.val i.property.1
    change Path _ (block i ++ stream J)
    rw [block,Classical.choose_spec (encoded i) P x S e h,encode,List.append_assoc]
    exact backward [] P _ (caps e h).1 (.pivot i e h (forward S ih))

theorem read_block (i : Index B) :
    (block i).map Prod.fst = i.val ∧ (block i).filterMap Prod.snd = [i] := by
  obtain ⟨P,x,S,e,h⟩ := pivot_exists 0 (Nat.zero_le _) i.val i.property.1
  rw [block,Classical.choose_spec (encoded i) P x S e h,encode]
  simp [free,Function.comp_def,e]

theorem read_stream (J : List (Index B)) :
    (stream J).map Prod.fst = shapes J ∧ (stream J).filterMap Prod.snd = J := by
  induction J with
  | nil => exact ⟨rfl,rfl⟩
  | cons i J ih =>
    change (block i ++ stream J).map _ = i.val ++ shapes J ∧
      (block i ++ stream J).filterMap _ = i::J
    simp [(read_block i).1,(read_block i).2,ih.1,ih.2]

theorem factorization (w : List (Token B)) :
    Path (.pre []) w ↔ ∃! J, w = stream J := by
  constructor
  · intro h
    obtain ⟨J,e⟩ := parsed h
    change w = stream J at e
    refine ⟨J,e,fun K f => ?_⟩
    exact (read_stream K).2.symm.trans
      ((congrArg (List.filterMap Prod.snd) (f.symm.trans e)).trans (read_stream J).2)
  · rintro ⟨J,rfl,_⟩
    exact accepts J

end
end Growth1324.Lower.MaskedJoins.Automaton
