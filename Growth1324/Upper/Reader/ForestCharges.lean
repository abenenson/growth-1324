import Growth1324.Upper.Reader.TenOpenings

open Contour Sites Ledger
namespace ForestScan

def move (s : Stack) (b : Bool) := if b then O s else C s

def finalStack (s : Stack) (w : Word) := w.foldl move s

variable (P : Word → ℕ)

/-- The actual charges along the retained contour. -/
def bill (s : Stack) : Word → ℕ
  | [] => 0
  | b::w => (if b then onOpen P s else onClose P s) + bill (move s b) w

/-- At a close with a pending vertex, the reference process charges P on the code of its full child word. -/
def full (s : Stack) : Word → ℕ
  | [] => 0
  | b::w => (if b then 0 else due P s) + full (next s b) w

theorem agreement (w : Word) {s : Stack} (h : Good s) :
    finalStack (keep s) w = keep (readWord s w) ∧
    paid P s + bill P (keep s) w = paid P (readWord s w) + full P s w := by
  induction w generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    have g : Good (next s b) := by cases b; exact goodPop h; exact goodPush h
    have m : move (keep s) b = keep (next s b) := by
      cases b
      · exact (projectClose h.1).symm
      exact (projectOpen s).symm
    have e : paid P s + (if b then onOpen P (keep s) else onClose P (keep s)) =
        paid P (next s b) + (if b then 0 else due P s) := by
      cases b
      · exact paidClose P h
      exact (paidOpen P s).trans (Nat.add_zero _).symm
    obtain ⟨a,c⟩ := ih g
    change finalStack (move (keep s) b) w = keep (readWord (next s b) w) ∧
      _ = paid P (readWord (next s b) w) + _
    rw [bill, full, m, a]
    exact ⟨rfl,by omega⟩

theorem fullAppend (s : Stack) (a b : Word) :
    full P s (a ++ b) = full P s a + full P (readWord s a) b := by
  induction a generalizing s with
  | nil => simp [readWord, full]
  | cons c a ih =>
    rw [List.cons_append,full,full,ih,add_assoc]
    rfl

/-- Independent forest grammar. The second argument lists the uncut child
word of every vertex, with one occurrence per vertex in preorder. -/
inductive Forest : Word → List Word → Prop
  | empty : Forest [] []
  | tree {x y xs ys} : Forest x xs → Forest y ys →
      Forest (true :: (x ++ false :: y)) (x :: (xs ++ ys))

def extendAll (s : Stack) (w : Word) : Stack := s.map (· ++ w)

theorem complete {w children} (h : Forest w children) (s : Stack) :
    readWord s w = extendAll s w ∧
    full P s w = (children.map (fun u ↦ P (code u))).sum := by
  induction h generalizing s with
  | empty => simp [readWord, extendAll, full]
  | @tree x y xs ys _ _ left right =>
    obtain ⟨a,b⟩ := left (push s)
    have m : extendAll (push s) x = x :: extendAll (grow true s) x := by
      simp [push,extendAll]
    rw [m] at a
    let t := pop (x :: extendAll (grow true s) x)
    obtain ⟨c,d⟩ := right t
    constructor
    · change readWord (push s) (x ++ false::y) = _
      rw [appendWord,a]
      change readWord t y = _
      rw [c]
      simp [t,extendAll,pop,grow,List.map_map,Function.comp_def]
    change 0 + full P (push s) (x ++ false::y) = _
    rw [zero_add,fullAppend,a,b]
    change _ + (P (code x) + full P t y) = _
    rw [d,List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    omega
/-- Reading a forest from the empty stack ends there and charges the code of each child word once. -/
theorem once {w children} (h : Forest w children) :
    finalStack [] w = [] ∧ bill P [] w = (children.map (fun u ↦ P (code u))).sum := by
  obtain ⟨a,b⟩ := complete P h []
  have e : readWord [] w = [] := a
  have g := agreement P w goodEmpty
  rw [e,b] at g
  exact ⟨g.1,Nat.add_left_cancel g.2⟩

end ForestScan
