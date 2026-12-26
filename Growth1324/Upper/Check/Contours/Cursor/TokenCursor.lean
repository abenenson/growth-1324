import Growth1324.Upper.Check.Contours.Cursor.Directory

/-! The cursor stores only pending nonempty forests. The initial frame is the root. -/
namespace ContourParts
open Contour Folded.Order

structure Frame where
  top : Bool
  parent : State
  up : Literal
  state : State
  lit : Literal
  children : Forest
  siblings : Forest

abbrev Cursor := List Frame

def beginTree (T : Tree) : Cursor :=
  [⟨true,T.root,T.head,T.root,T.head,T.forest,.nil⟩]

def push (p : State) (u : Literal) (f : Forest) (k : Cursor) : Cursor :=
  match f with
  | .nil => k
  | .cons s x c t => ⟨false,p,u,s,x,c,t⟩ :: k

def resume (a : Frame) (k : Cursor) : Cursor :=
  push a.state a.lit a.children (push a.parent a.up a.siblings k)

def edge (B : Book) (a : Frame) : Bool :=
  if a.top then decide (a.state = ao ∧ a.lit = expected B a.state)
  else decide (advance a.state = a.parent ∧ a.state ≠ ao ∧ a.lit = expected B a.state)

def fits (B : Book) (s : State) : Bool :=
  decide (4*B.q s < 3*Packed.Q ∧
    ∀ row ∈ (expected B s).here.toList, row.length = 26 ∧ ∀ v ∈ row, v ≤ 2^43)

def test (B : Book) (d : Directory) (i : ℕ) (a : Frame) : Bool :=
  edge B a && fits B a.state && ContourBinding.rowOK B a.state a.lit a.up &&
    entry d i a.state

/-- Specification only. These lists are absent from the executable traversal. -/
noncomputable def states : Cursor → List State
  | [] => []
  | a :: k => a.state :: (keys a.children ++ (keys a.siblings ++ states k))

abbrev Triple := State × Literal × Literal

def pairStep (_ : State) (x : Literal) (p : Literal × Literal) := (x,p.1)

noncomputable def stream : Cursor → List Triple
  | [] => []
  | a :: k => (a.state,a.lit,a.up) ::
      (walk pairStep (a.lit,a.lit) a.children ++
        (walk pairStep (a.up,a.up) a.siblings ++ stream k))

def Shape (B : Book) : Cursor → Prop
  | [] => True
  | a :: k => edge B a = true ∧ valid B a.state a.children = true ∧
      valid B a.parent a.siblings = true ∧ Shape B k

theorem same_walk (u v : Literal) (f : Forest) :
    walk pairStep (u,v) f = walk pairStep (u,u) f := by
  induction f with
  | nil => rfl
  | cons s x c t _ ht =>
    rw [walk,walk,ht]
    rfl

theorem states_push (p : State) (u : Literal) (f : Forest) (k : Cursor) :
    states (push p u f k) = keys f ++ states k := by
  cases f <;> simp only [push,states,keys,List.nil_append,List.cons_append,List.append_assoc]

theorem stream_push (p : State) (u : Literal) (f : Forest) (k : Cursor) :
    stream (push p u f k) = walk pairStep (u,u) f ++ stream k := by
  cases f with
  | nil => rfl
  | cons s x c t =>
    simp only [push,stream,walk,List.cons_append,List.append_assoc]
    rw [show pairStep s x (u,u) = (x,u) from rfl,same_walk x u]

theorem shape_push (B : Book) (p : State) (u : Literal) (f : Forest) (k : Cursor) :
    Shape B (push p u f k) ↔ valid B p f = true ∧ Shape B k := by
  cases f <;> simp only [push,Shape,edge,valid,Bool.and_eq_true,and_assoc,
    Bool.false_eq_true,↓reduceIte,true_and]

theorem states_step (a : Frame) (k : Cursor) :
    states (a :: k) = a.state :: states (resume a k) := by
  rw [states,resume,states_push,states_push]

theorem stream_step (a : Frame) (k : Cursor) :
    stream (a :: k) = (a.state,a.lit,a.up) :: stream (resume a k) := by
  rw [stream,resume,stream_push,stream_push]

theorem shape_step (B : Book) (a : Frame) (k : Cursor) :
    Shape B (a :: k) ↔ edge B a = true ∧ Shape B (resume a k) := by
  rw [Shape,resume,shape_push,shape_push]

def Remaining (B : Book) (d : Directory) (i : ℕ) (k : Cursor) : Prop :=
  Shape B k ∧ (∀ s ∈ states k, fits B s = true) ∧
  (∀ z ∈ stream k, ContourBinding.rowOK B z.1 z.2.1 z.2.2 = true) ∧
  Indexed d i (states k) ∧ i + (states k).length = d.size

theorem remaining_step (B : Book) (d : Directory) (i : ℕ) (a : Frame) (k : Cursor) :
    Remaining B d i (a :: k) ↔ test B d i a = true ∧ Remaining B d (i+1) (resume a k) := by
  unfold Remaining test
  rw [shape_step,states_step,stream_step,List.forall_mem_cons,List.forall_mem_cons,
    indexed_cons,List.length_cons,Nat.add_comm (states _).length 1,← Nat.add_assoc]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨e,sh⟩,⟨f,fs⟩,⟨r,rs⟩,⟨v,vs⟩,n⟩
    exact ⟨⟨⟨⟨e,f⟩,r⟩,v⟩,sh,fs,rs,vs,n⟩
  rintro ⟨⟨⟨⟨e,f⟩,r⟩,v⟩,sh,fs,rs,vs,n⟩
  exact ⟨⟨e,sh⟩,⟨f,fs⟩,⟨r,rs⟩,⟨v,vs⟩,n⟩

theorem begin_states (T : Tree) : states (beginTree T) = order T := by
  simp only [beginTree,states,keys,List.append_nil,order]

theorem begin_stream (T : Tree) : stream (beginTree T) = passed T := by
  simp only [beginTree,stream,walk,List.append_nil]
  rfl

def header (B : Book) (d : Directory) := decide (B.H [] = ContourBinding.U) &&
  hit d (enter start)

theorem initial_iff (B : Book) (T : Tree) :
    (∃ d, header B d = true ∧ Remaining B d 0 (beginTree T)) ↔
      ContourBinding.accept B T = true := by
  simp only [header,Bool.and_eq_true,decide_eq_true_eq,Remaining,begin_states,begin_stream,
    Nat.zero_add,fits,ContourBinding.accept,format]
  have sh : Shape B (beginTree T) ↔ (T.root = ao ∧ T.head = expected B T.root) ∧
      valid B T.root T.forest = true := by
    simp [beginTree,Shape,edge,valid]
  simp only [sh]
  constructor
  · rintro ⟨d,⟨price,h⟩,⟨root,validity⟩,fmt,rows,ids,n⟩
    refine ⟨?_,fmt,price,rows⟩
    rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨root,validity⟩,inventory_of_index h n ids⟩
  rintro ⟨ok,fmt,price,rows⟩
  obtain ⟨d,h,n,ids⟩ := index_of_check ok
  exact ⟨d,⟨price,h⟩,⟨(unpack ok).1,(unpack ok).2.1⟩,fmt,rows,ids,n⟩

end ContourParts
