import Growth1324.Upper.Check.Payments.Columns.Gap.GapBlocks

/-! Presence of the records that the row check reads.

`PayTab.Tab.get` returns a default for a missing record. For feature rows and stored rows the
default is the empty list, and an accepted row check already excludes it. The default walk is a
well-formed walk, so a walk needs its own test. It also compares the key kept in the record. -/
namespace GapRow
open PayWalk PayTab

/-- `Tab.get` without a default. -/
def find {α : Type} : Tab α → ℕ → ℕ → Option α
  | .leaf a, 0, i => if i = 0 then some a else none
  | .node l r, h+1, i => if i < 2^h then find l h i else find r h (i-2^h)
  | _, _, _ => none

theorem get_find {α : Type} (d : α) (t : Tab α) (h i : ℕ) :
    t.get d h i = (find t h i).getD d := by
  induction t generalizing h i with
  | leaf a =>
    rcases h with _|h
    · by_cases z : i = 0 <;> simp [Tab.get,find,z]
    rfl
  | node l r left right =>
    rcases h with _|h
    · rfl
    change (if i < 2^h then l.get d h i else r.get d h (i-2^h)) =
      (if i < 2^h then find l h i else find r h (i-2^h)).getD d
    by_cases z : i < 2^h
    · rw [ite_eq_left z,ite_eq_left z]
      exact left h i
    · rw [ite_eq_right z,ite_eq_right z]
      exact right h (i-2^h)

/-- A row with at least one entry comes from a stored record. -/
theorem record_of_entry {t : Tab (List ℕ)} {h i j : ℕ}
    (e : ((t.get [] h i)[j]?).isSome = true) : (find t h i).isSome = true := by
  rw [get_find] at e
  cases z : find t h i with
  | none =>
    rw [z] at e
    exact absurd e (by simp)
  | some a => rfl

variable {n : ℕ}

/-- The walk of state `i` is stored, under the key `i`. -/
def walkHere (t : Tab (Walk n)) (h : ℕ) (i : Fin n) : Bool :=
  match find t h i.val with
  | some w => decide (w.origin = i)
  | none => false

theorem walk_here {t : Tab (Walk n)} {h : ℕ} {i : Fin n} (ok : walkHere t h i = true) :
    ∃ w, find t h i.val = some w ∧ w.origin = i ∧ ∀ d, t.get d h i.val = w := by
  unfold walkHere at ok
  cases z : find t h i.val with
  | none =>
    rw [z] at ok
    exact absurd ok Bool.false_ne_true
  | some w =>
    rw [z] at ok
    refine ⟨w,rfl,of_decide_eq_true ok,fun d => ?_⟩
    rw [get_find,z]
    rfl

/-- For a real packet, an accepted row check shows that the feature records of the site and of all
eleven cells are stored. The walk itself needs `walkHere`. -/
theorem packet_present (x : Sharded.Input) (T : TreeCache x) {i : Fin x.data.n} {g : List ℕ}
    (ok : rowOK (rowAt x T) i (walkAt x T i) g = true) :
    (find T.rows 15 i.val).isSome = true ∧
      ∀ t, (find T.rows 15 (dest (walkAt x T i) t).val).isSome = true := by
  have p := row_present ok 0
  exact ⟨record_of_entry p.1,fun t => record_of_entry (p.2.1 t)⟩

end GapRow
