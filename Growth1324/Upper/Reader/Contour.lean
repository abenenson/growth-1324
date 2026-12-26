import Growth1324.Upper.Reader.Token

open Function
namespace Contour

/-- True opens a vertex, false closes one. Each pending frame stores the word
since its open, youngest first. The oldest retained frame gives the suffix. -/
abbrev Word := List Bool
abbrev Stack := List Word

def size (w : Word) := w.count true

def keep (s : Stack) := s.filter fun w ↦ decide (size w < 10)

def grow (b : Bool) (s : Stack) := s.map fun w ↦ w ++ [b]

def push (s : Stack) : Stack := [] :: grow true s

def pop (s : Stack) : Stack := grow false s.tail

def age (s : Stack) := keep (grow true s)

def O (s : Stack) : Stack := [] :: age s

def C (s : Stack) := pop s

def suffix (s : Stack) : Word := s.getLast?.elim [] (true :: ·)

def Boundary (s : Stack) : Prop := ∀ w ∈ s, w.getLast? = some false

theorem closed (s : Stack) : Boundary (C s) := by
  intro w hw
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
  simp

theorem emptyBoundary : Boundary [] := by
  simp [Boundary]

theorem opening (s : Stack) : ¬ Boundary (O s) := by
  intro h
  have e := h [] List.mem_cons_self
  contradiction

theorem suffixClose (s : Stack) (h : Boundary s) :
    suffix s = [] ∨ (suffix s).getLast? = some false := by
  unfold suffix
  cases e : s.getLast? with
  | none => exact Or.inl rfl
  | some w =>
    have hw := h w (List.mem_of_getLast? e)
    cases w with
    | nil => contradiction
    | cons a w => exact Or.inr hw

theorem sizeO (w : Word) : size (w ++ [true]) = size w + 1 := by
  simp [size]

theorem sizeC (w : Word) : size (w ++ [false]) = size w := by
  simp [size]

theorem ageAppend (s t : Stack) : age (s ++ t) = age s ++ age t := by
  simp [age, grow, keep]

theorem transient (n : ℕ) (s : Stack) :
    O^[n] s = O^[n] [] ++ age^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply' O n s, iterate_succ_apply' O n [], iterate_succ_apply' age, ih]
    simp only [O, ageAppend, List.cons_append]

theorem aged (n : ℕ) (s : Stack) (w : Word) (h : w ∈ age^[n+1] s) :
    n+1 ≤ size w ∧ size w < 10 := by
  rw [iterate_succ_apply'] at h
  obtain ⟨a,b⟩ := List.mem_filter.mp h
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp a
  refine ⟨?_, of_decide_eq_true b⟩
  rw [sizeO]
  cases n with
  | zero => omega
  | succ n => exact Nat.succ_le_succ (aged n s u hu).1

def loop := O^[10] []

theorem uniform (s : Stack) : O^[10] s = loop := by
  have z : age^[10] s = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    have h := aged 9 s w hw
    omega
  rw [transient, z, List.append_nil]
  rfl

theorem loopFixed : O loop = loop := by
  calc
    O loop = O^[11] [] := (iterate_succ_apply' O 10 []).symm
    _ = loop := uniform (O [])

theorem onlyLoop {s : Stack} (h : O s = s) : s = loop := by
  exact (iterate_fixed h 10).symm.trans (uniform s)

/-- Reachability includes arbitrary closes at empty. -/
inductive Reach : Stack → Prop
  | nil : Reach []
  | up {s} : Reach s → Reach (O s)
  | down {s} : Reach s → Reach (C s)

abbrev Site := {s : Stack // Reach s ∧ Boundary s}

def start : Site := ⟨[], .nil, emptyBoundary⟩

def after (s : Stack) (h : Reach s) : Site := ⟨C s, .down h, closed s⟩

abbrev State := {s : Stack // Reach s}

def enter (i : Site) : State := ⟨i.val, i.property.1⟩

def advance (s : State) : State := ⟨O s.val, .up s.property⟩

def finish (s : State) := after s.val s.property

theorem stopPreserves (i : Site) : Boundary (enter i).val := by
  exact i.property.2

theorem advanceVal (t : ℕ) (s : State) : (advance^[t] s).val = O^[t] s.val := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', iterate_succ_apply' O]
    exact congrArg O ih

theorem stable (s : State) : advance (advance^[10] s) = advance^[10] s := by
  apply Subtype.ext
  change O (advance^[10] s).val = _
  rw [advanceVal, uniform, loopFixed]

end Contour
