import Growth1324.Upper.Check.Contours.Tiers.BoundaryStates

/-! Pending siblings retain the word that entered their forest. The only
special frame is the root, whose word is supplied by the plan. -/
namespace TierWalk
open Contour Folded.Order

structure Frame where
  top : Bool
  up : ℕ
  state : State
  lit : Literal
  children : Forest
  siblings : Forest

abbrev Cursor := List Frame

def initial (T : Tree) (seed : ℕ) : Cursor :=
  [⟨true,seed,T.root,T.head,T.forest,.nil⟩]

def push (up : ℕ) (F : Forest) (k : Cursor) : Cursor :=
  match F with
  | .nil => k
  | .cons s x c t => ⟨false,up,s,x,c,t⟩ :: k

def value (f : Update) (a : Frame) : ℕ :=
  if a.top then a.up else f a.state a.lit a.up

def resume (a : Frame) (v : ℕ) (k : Cursor) : Cursor :=
  push v a.children (push a.up a.siblings k)

abbrev Test := State → ℕ → Bool

variable (f : Update) (p : Test)

def run : ℕ → Cursor → Option Cursor
  | 0, k => some k
  | _+1, [] => none
  | n+1, a :: k =>
    let v := value f a
    if p a.state v then run n (resume a v k) else none

/-- Proof specification only. A running window never constructs these lists. -/
noncomputable def stream : Cursor → List (State × ℕ)
  | [] => []
  | a :: k =>
    let v := value f a
    (a.state,v) :: (walk f v a.children ++ (walk f a.up a.siblings ++ stream k))

theorem stream_push (u : ℕ) (F : Forest) (k : Cursor) :
    stream f (push u F k) = walk f u F ++ stream f k := by
  cases F <;> simp [push,stream,value,walk,List.append_assoc]

theorem unfold_step (a : Frame) (k : Cursor) :
    stream f (a :: k) =
      (a.state,value f a) :: stream f (resume a (value f a) k) := by
  rw [stream,resume,stream_push,stream_push]

theorem begin_trace (T : Tree) (seed : ℕ) :
    stream f (initial T seed) = trace T (fun _ => seed) f := by
  simp [initial,stream,value,walk,trace]

theorem run_add (i n : ℕ) (k : Cursor) :
    run f p (i+n) k = (run f p i k).bind (run f p n) := by
  induction i generalizing k with
  | zero => simp [run]
  | succ i ih =>
    rw [Nat.succ_add]
    cases k with
    | nil => simp [run]
    | cons a k =>
      simp only [run]
      split <;> simp only [ih,Option.bind_none]

variable {f p} {n : ℕ} {k out : Cursor}

theorem split_run (ok : run f p n k = some out) :
    ∃ part : List (State × ℕ), part.length = n ∧ stream f k = part ++ stream f out ∧
      ∀ z ∈ part, p z.1 z.2 = true := by
  induction n generalizing k with
  | zero =>
    rw [run,Option.some.injEq] at ok
    exact ⟨[],rfl,by rw [ok,List.nil_append],by simp⟩
  | succ n ih =>
    cases k with
    | nil => simp [run] at ok
    | cons a k =>
      simp only [run] at ok
      split at ok
      · next h =>
        obtain ⟨l,len,eq,all⟩ := ih ok
        exact ⟨(a.state,value f a) :: l,by rw [List.length_cons,len],
          by rw [unfold_step,eq,List.cons_append],List.forall_mem_cons.mpr ⟨h,all⟩⟩
      contradiction

theorem suffix_exact (ok : run f p n k = some out) :
    (stream f k).drop n = stream f out ∧ (stream f k).length = n + (stream f out).length := by
  obtain ⟨l,len,eq,_⟩ := split_run ok
  rw [eq,← len,List.drop_left,List.length_append]
  exact ⟨rfl,rfl⟩

theorem empty_iff :
    run f p n k = some [] ↔ (stream f k).length = n ∧ ∀ z ∈ stream f k, p z.1 z.2 = true := by
  constructor
  · intro h
    obtain ⟨l,len,eq,all⟩ := split_run h
    rw [eq,stream,List.append_nil]
    exact ⟨len,all⟩
  induction n generalizing k with
  | zero =>
    cases k with
    | nil => exact fun _ => rfl
    | cons a k => simp [unfold_step]
  | succ n ih =>
    cases k with
    | nil => simp [stream]
    | cons a k =>
      rw [unfold_step,List.length_cons,Nat.succ.injEq,List.forall_mem_cons]
      rintro ⟨len,h,all⟩
      simp only [run,ite_eq_left h]
      exact ih ⟨len,all⟩

/-- Arbitrary depth, arbitrary continuation, including across any subdivision
of this run by run_add. No word from a descendant escapes into the tail. -/
theorem forest_return (u : ℕ) (F : Forest) (k : Cursor)
    (ok : Fused.walkAll f p u F = true) :
    run f p (keys F).length (push u F k) = some k := by
  induction F generalizing u k with
  | nil => rfl
  | cons s x c t hc ht =>
    rw [Fused.walkAll,Bool.and_eq_true,Bool.and_eq_true] at ok
    simp only [keys,List.length_cons,List.length_append,push,run,value,Bool.false_eq_true,
      ↓reduceIte,ite_eq_left ok.1.1,resume]
    change run f p ((keys c).length + (keys t).length) (push (f s x u) c (push u t k)) = some k
    rw [run_add,hc _ _ ok.1.2]
    exact ht _ _ ok.2

end TierWalk
