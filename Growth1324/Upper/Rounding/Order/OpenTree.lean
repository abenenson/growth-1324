import Growth1324.Upper.Rounding.Error.LocalLift

/-! A first-child, next-sibling representation of an ordered open tree. -/
namespace Folded.Order
open Contour

def ao : State := advance^[10] (enter start)

theorem fixed_iff (s : State) : advance s = s ↔ s = ao := by
  constructor
  · intro h
    apply Subtype.ext
    rw [ao, advanceVal, uniform]
    exact onlyLoop (congrArg Subtype.val h)
  rintro rfl
  exact stable _

/-- The expiry code is external to the stack machine. Prices share one codebook. -/
structure Book where
  q : State → ℕ
  g : State → ℕ
  H : Word → ℕ
  expiry : State → Option Word
  phi : Site → List ℕ

structure Literal where
  q : ℕ
  g : ℕ
  gc : ℕ
  hs : ℕ
  ho : Option ℕ
  close : Option (List ℕ)
  here : Option (List ℕ)
  layout : List (Fin 8)
  deriving DecidableEq

def expected (B : Book) (s : State) : Literal :=
  letI : Decidable (Boundary s.val) :=
    inferInstanceAs (Decidable (∀ w ∈ s.val, w.getLast? = some false))
  { q := B.q s, g := B.g s, gc := B.g (enter (finish s))
    hs := B.H (suffix s.val), ho := (B.expiry s).map B.H
    close := if finish s = start then none else some (B.phi (finish s))
    here := if h : Boundary s.val then some (B.phi ⟨s.val,s.property,h⟩) else none
    layout := [0,1,2,3,4,5,7] }

def closeRow (B : Book) (x : Literal) := x.close.getD (B.phi start)

theorem close_eq (B : Book) (s : State) :
    closeRow B (expected B s) = B.phi (finish s) := by
  by_cases h : finish s = start <;> simp [closeRow, expected, h]

theorem here_eq (B : Book) (i : Site) :
    (expected B (enter i)).here = some (B.phi i) := by
  simp [expected, enter, i.property.2]

inductive Forest where
  | nil
  | cons (s : State) (x : Literal) (children siblings : Forest)

structure Tree where
  root : State
  head : Literal
  forest : Forest

def keys : Forest → List State
  | .nil => []
  | .cons s _ c t => s :: (keys c ++ keys t)

def order (T : Tree) := T.root :: keys T.forest

def valid (B : Book) (p : State) : Forest → Bool
  | .nil => true
  | .cons s x c t =>
    decide (advance s = p ∧ s ≠ ao ∧ x = expected B s) && valid B s c && valid B p t

/-- Check finite closure locally. No enumeration of the state type is an input. -/
def inventory (l : List State) : Bool :=
  decide (l.Nodup ∧ enter start ∈ l ∧
    ∀ s ∈ l, advance s ∈ l ∧ enter (finish s) ∈ l)

def check (B : Book) (T : Tree) : Bool :=
  decide (T.root = ao ∧ T.head = expected B T.root) &&
    valid B T.root T.forest && inventory (order T)

variable {B : Book} {T : Tree}

theorem unpack (h : check B T = true) :
    (T.root = ao ∧ T.head = expected B T.root) ∧
    valid B T.root T.forest = true ∧ inventory (order T) = true := by
  simpa only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

theorem unique (h : check B T = true) : (order T).Nodup := by
  have v := (unpack h).2.2
  unfold inventory at v
  exact (of_decide_eq_true v).1

theorem cover (h : check B T = true) (s : State) : s ∈ order T := by
  have v := (unpack h).2.2
  unfold inventory at v
  obtain ⟨_,base,steps⟩ := of_decide_eq_true v
  obtain ⟨u,hu⟩ := s
  induction hu with
  | nil => exact base
  | up h ih => exact (steps _ ih).1
  | down h ih => exact (steps _ ih).2
/-- In a checked tree each state occurs at exactly one index of the traversal order. -/
theorem exactly_once (h : check B T = true) (s : State) :
    ∃! i : Fin (order T).length, (order T).get i = s := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (cover h s)
  exact ⟨i, hi, fun j hj => List.nodup_iff_injective_get.mp (unique h) (hj.trans hi.symm)⟩

variable {A : Type}

/-- Compute each child from its parent's value. Siblings receive the same argument. -/
def walk (step : State → Literal → A → A) (up : A) : Forest → List (State × A)
  | .nil => []
  | .cons s x c t =>
    let v := step s x up
    (s,v) :: (walk step v c ++ walk step up t)

def trace (T : Tree) (seed : Literal → A) (step : State → Literal → A → A) :=
  (T.root,seed T.head) :: walk step (seed T.head) T.forest

theorem walk_keys (step : State → Literal → A → A) (up : A) (f : Forest) :
    (walk step up f).map Prod.fst = keys f := by
  induction f generalizing up with
  | nil => rfl
  | cons s x c t hc ht => simp only [walk, keys, List.map_cons, List.map_append, hc, ht]

theorem trace_order (T : Tree) (seed : Literal → A) (step : State → Literal → A → A) :
    (trace T seed step).map Prod.fst = order T := by
  rw [trace, List.map_cons, walk_keys]
  rfl

def At (B : Book) (seed : Literal → A) (step : State → Literal → A → A)
    (u : State → A) (s : State) :=
  u s = if s = ao then seed (expected B s) else step s (expected B s) (u (advance s))

theorem walk_at (seed : Literal → A) (step : State → Literal → A → A)
    (u : State → A) (p : State) (f : Forest) (ok : valid B p f = true)
    (read : ∀ z ∈ walk step (u p) f, u z.1 = z.2) :
    ∀ s ∈ keys f, At B seed step u s := by
  induction f generalizing p with
  | nil => simp [keys]
  | cons s x c t hc ht =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hp,hn,hx⟩,vc⟩,vt⟩ := ok
    simp only [walk, List.forall_mem_cons, List.forall_mem_append] at read
    obtain ⟨hv,rc,rt⟩ := read
    rw [keys, List.forall_mem_cons, List.forall_mem_append]
    refine ⟨?_, hc s vc ?_, ht p vt rt⟩
    · rw [At, ite_eq_right hn, hp, ← hx, hv]
    rw [hv]
    exact rc

/-- The readback is uniquely determined on the entire trace. Its recurrence is a conclusion. -/
theorem traversal (h : check B T = true) (seed : Literal → A)
    (step : State → Literal → A → A) :
    ∃ u : State → A, (∀ s, (s,u s) ∈ trace T seed step) ∧
      (∀ z ∈ trace T seed step, u z.1 = z.2) ∧ ∀ s, At B seed step u s := by
  have nd : ((trace T seed step).map Prod.fst).Nodup := by
    rw [trace_order]
    exact unique h
  have mem (s : State) : ∃ v, (s,v) ∈ trace T seed step := by
    have hs := cover h s
    rw [← trace_order T seed step] at hs
    obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp hs
    exact ⟨v,hv⟩
  choose u hu using mem
  have read : ∀ z ∈ trace T seed step, u z.1 = z.2 :=
    fun z hz => congrArg Prod.snd (List.inj_on_of_nodup_map nd (hu z.1) hz rfl)
  refine ⟨u,hu,read,fun s => ?_⟩
  obtain ⟨⟨hr,hx⟩,vf,_⟩ := unpack h
  rw [trace, List.forall_mem_cons] at read
  change u T.root = seed T.head ∧ _ at read
  rcases List.mem_cons.mp (cover h s) with rfl | hs
  · rw [At, ite_eq_left hr, read.1, hx]
  apply walk_at seed step u T.root T.forest vf _ s hs
  rw [read.1]
  exact read.2

end Folded.Order
