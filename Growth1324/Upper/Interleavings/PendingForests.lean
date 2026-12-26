import Growth1324.Upper.Interleavings.Placement

open Placement Contour Sites ForestScan
namespace Frames

def Complete (w : Word) := ∃ xs, Forest w xs

theorem nil : Complete [] := ⟨[],.empty⟩

theorem tree {u v} (a : Complete u) (b : Complete v) :
    Complete (true :: (u ++ false :: v)) := by
  obtain ⟨_,x⟩ := a
  obtain ⟨_,y⟩ := b
  exact ⟨_,.tree x y⟩

theorem cat {u v} (a : Complete u) (b : Complete v) : Complete (u ++ v) := by
  obtain ⟨_,a⟩ := a
  induction a with
  | empty => exact b
  | tree h _ _ ih =>
    rw [List.cons_append,List.append_assoc,List.cons_append]
    exact tree ⟨_,h⟩ ih

theorem readComplete {w} (a : Complete w) (s : Stack) :
    readWord s w = extendAll s w := by
  obtain ⟨_,h⟩ := a
  exact (complete (fun _ ↦ 0) h s).1

/-- Every unmatched opening is followed by a complete forest up to the
next unmatched opening or the end. These are the actual pending frames. -/
inductive Depth : Word → ℕ → Prop
  | base {w} : Complete w → Depth w 0
  | up {w x n} : Depth w n → Complete x → Depth (w ++ true :: x) (n+1)

theorem extendDepth {w n x} (a : Depth w n) (b : Complete x) : Depth (w ++ x) n := by
  cases a with
  | base c => exact .base (cat c b)
  | up d c =>
    rw [List.append_assoc,List.cons_append]
    exact .up d (cat c b)

theorem merge {w x n m} (a : Depth w n) (b : Depth x m) : Depth (w ++ x) (n+m) := by
  induction b with
  | base c => exact extendDepth a c
  | up _ c ih =>
    rw [← List.append_assoc]
    exact .up ih c

theorem opens {w n} (a : Depth w n) (t : ℕ) :
    Depth (w ++ List.replicate t true) (n+t) := by
  induction t with
  | zero => simpa using a
  | succ t ih =>
    rw [List.replicate_succ',← List.append_assoc]
    exact .up ih nil

theorem popOne {w n} (a : Depth w (n+1)) : Depth (w ++ [false]) n := by
  cases a with
  | up d c =>
    rw [List.append_assoc,List.cons_append]
    exact extendDepth d (tree c nil)

theorem emit {w n t} (a : Depth w n) (h : 0 < n+t) :
    Depth (w ++ block t) (n+t-1) := by
  rw [block,← List.append_assoc]
  have d := opens a t
  generalize n+t = k at h d ⊢
  cases k with
  | zero => contradiction
  | succ => exact popOne d

/-- Read the prefix above an arbitrary frozen stack. Every old frame
remains in place with precisely the new letters appended to it. -/
theorem actual {w n} (a : Depth w n) (s : Stack) :
    (readWord [] w).length = n ∧ readWord s w = readWord [] w ++ extendAll s w := by
  induction a with
  | base h =>
    rw [readComplete h,readComplete h]
    exact ⟨rfl,rfl⟩
  | @up w x n _ h ih =>
    obtain ⟨l,e⟩ := ih
    rw [appendWord,appendWord]
    change (readWord (push (readWord [] w)) x).length = _ ∧
      readWord (push (readWord s w)) x = readWord (push (readWord [] w)) x ++ _
    rw [readComplete h,readComplete h,e]
    simp [push,grow,extendAll,List.map_map,Function.comp_def,l]

/-- Full words impose a separate constraint at level zero. -/
def Valid : Stack → Word → Prop
  | _, [] => True
  | s, true::w => Valid (push s) w
  | s, false::w => s ≠ [] ∧ Valid (pop s) w

theorem validAppend (s : Stack) (u v : Word) :
    Valid s (u ++ v) ↔ Valid s u ∧ Valid (readWord s u) v := by
  induction u generalizing s with
  | nil => simp [Valid,readWord]
  | cons b u ih =>
    cases b with
    | true => exact ih (push s)
    | false =>
      change (s ≠ [] ∧ Valid (pop s) (u ++ v)) ↔
        (s ≠ [] ∧ Valid (pop s) u) ∧ Valid (readWord (pop s) u) v
      rw [ih,and_assoc]

theorem valid {w} (a : Complete w) (s : Stack) : Valid s w := by
  obtain ⟨_,a⟩ := a
  induction a generalizing s with
  | empty => exact True.intro
  | @tree x y xs ys h _ ih jh =>
    change Valid (push s) (x ++ false::y)
    rw [validAppend,readComplete ⟨_,h⟩,Valid]
    exact ⟨ih _,by simp [extendAll,push],jh _⟩

theorem noBare {w v} (a : Complete (w ++ false :: v)) (b : Complete w) : False := by
  have h := ((validAppend [] w _).mp (valid a [])).2
  rw [readComplete b,Valid] at h
  exact h.1 rfl

theorem zero {w n} (a : Depth w n) (c : Complete w) : n = 0 := by
  have h := (actual a []).1
  rw [readComplete c] at h
  exact h.symm

/-- A pending frame at a token cut has an already closed descendant. -/
theorem earlier {es : History} {n} (h : Depth (output es) (n+1)) :
    ∃ u x, output es = u ++ true :: x ∧ Complete x ∧ 0 < x.count false := by
  generalize e : output es = w at h
  cases h with
  | @up u x _ _ c =>
    refine ⟨u,x,rfl,c,?_⟩
    have b := boundary es
    rw [e] at b
    cases x using List.reverseRecOn with
    | nil => simp at b
    | append_singleton l t =>
      rw [← List.cons_append,← List.append_assoc] at b
      have last := b.resolve_left (by simp)
      rw [List.getLast?_concat] at last
      cases Option.some.inj last
      simp

end Frames
