import Growth1324.Upper.Keys.Masks.MaskClosure

open Graph
namespace PayShard

/-- At the empty suffix remember whether the last letter was an open. -/
def keep (b : Bool) (w : Word) :=
  if w = [] then b else decide (w.getLast? = some false)

/-- Specification for the count and rank proofs only. -/
noncomputable def branch (f d a : Nat) (b : Bool) := (pool f d a).filter (keep b)
def initial (b : Bool) : List Word := if b then [[]] else []

theorem shift (b c : Bool) : keep b ∘ List.cons c = keep (!c) := by
  funext w
  cases w with
  | nil => cases c <;> rfl
  | cons x xs => simp [keep]

theorem branchStep (f d a : Nat) (b : Bool) :
    branch (f+1) d a b = initial b ++
      ((if a = 0 then [] else branch f (d+1) (a-1) true).map (List.cons false) ++
       (if d = 0 then [] else branch f (d-1) a false).map (List.cons true)) := by
  unfold branch
  rw [pool,List.filter_cons,List.filter_append,List.filter_map,List.filter_map,shift,shift]
  cases b <;> simp only [keep,ite_true,initial,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,ite_false,List.nil_append,List.cons_append] <;>
    split <;> split <;> rfl

/-- At fuel f the reachable depth is f - 2*a. Each positive fuel gives ten counts
excluding the empty suffix. Only the previous row is needed. -/
def cell (r : Array Nat) (a : Nat) := r[a]?.getD 0

def counts : Nat → Array Nat
  | 0 => #[]
  | f+1 =>
    let r := counts f
    Array.ofFn fun i : Fin 10 =>
      let a := i.val
      (if a = 0 then 0 else cell r (a-1) + 1) +
        (if f+1 = 2*a then 0 else cell r a)

theorem countsStep (f d a : Nat) (ha : a < 10) (hf : f+1 = d + 2*a) :
    cell (counts (f+1)) a =
      (if a = 0 then 0 else cell (counts f) (a-1) + 1) +
      (if d = 0 then 0 else cell (counts f) a) := by
  rw [counts,cell,Array.getElem?_ofFn,dite_eq_left ha]
  simp only [Option.getD_some,show f+1 = 2*a ↔ d = 0 by omega]
/-- For `a < 10` and `f = d + 2*a`, the count plus the optional empty suffix gives the branch length. -/
theorem lengthBranch (f d a : Nat) (b : Bool) (ha : a < 10) (hf : f = d + 2*a) :
    (branch f d a b).length = cell (counts f) a + b.toNat := by
  induction f generalizing d a b with
  | zero =>
    have h : a = 0 := by omega
    subst a
    cases b <;> rfl
  | succ f ih =>
    rw [branchStep,List.length_append,List.length_append,List.length_map,List.length_map,
      countsStep f d a ha hf]
    have z : (initial b).length = b.toNat := by cases b <;> rfl
    rw [z]
    by_cases e : a = 0
    · rw [ite_eq_left e,ite_eq_left e,List.length_nil]
      split
      · simp
      · rw [ih _ _ _ ha (by omega)]
        simp [Nat.add_comm]
    rw [ite_eq_right e,ite_eq_right e,ih _ _ _ (by omega) (by omega)]
    split
    · simp [Nat.add_comm]
    · rw [ih _ _ _ ha (by omega)]
      simp [Nat.add_comm,Nat.add_left_comm]

def digit : Nat → Nat → Nat → Bool → Word → Nat
  | 0, _, _, _, _ => 0
  | _+1, _, _, _, [] => 0
  | f+1, d, a, b, false :: w => digit f (d+1) (a-1) true w + b.toNat
  | f+1, d, a, b, true :: w => digit f (d-1) a false w +
      (if a = 0 then 0 else cell (counts f) (a-1) + 1) + b.toNat

theorem mapDigit (l : List Word) (c : Bool) (w : Word) :
    (l.map (List.cons c)).idxOf (c :: w) = l.idxOf w := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.map_cons,List.idxOf_cons,List.idxOf_cons,ih]
    simp

theorem index (f d a : Nat) (b : Bool) {w : Word}
    (ha : a < 10) (hf : f = d + 2*a) (hw : w ∈ branch f d a b) :
    (branch f d a b).idxOf w = digit f d a b w := by
  induction f generalizing d a b w with
  | zero =>
    have eq := (pool_mem _ _ _ _).mp (List.mem_filter.mp hw).1
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero eq.1)
    cases b <;> rfl
  | succ f ih =>
    cases w with
    | nil => cases b <;> simp [branch,keep,pool] at hw <;> rfl
    | cons c w =>
      rw [branchStep] at hw ⊢
      have excluded : c :: w ∉ initial b := by cases b <;> simp [initial]
      have len : (initial b).length = b.toNat := by cases b <;> rfl
      rw [List.idxOf_append,ite_eq_right excluded,len,List.idxOf_append]
      have mem := (List.mem_append.mp hw).resolve_left excluded
      cases c with
      | false =>
        have left := (List.mem_append.mp mem).resolve_right (by simp)
        rw [ite_eq_left left,mapDigit,digit]
        by_cases ea : a = 0
        · simp [ea] at left
        rw [ite_eq_right ea] at left ⊢
        rw [ih (d+1) (a-1) true (w := w) (by omega) (by omega) (by simpa using left)]
      | true =>
        have right := (List.mem_append.mp mem).resolve_left (by simp)
        rw [ite_eq_right (by simp),mapDigit,List.length_map,digit]
        by_cases hd : d = 0
        · simp [hd] at right
        rw [ite_eq_right hd] at right ⊢
        rw [ih (d-1) a false (w := w) ha (by omega) (by simpa using right)]
        split
        · rfl
        · rw [lengthBranch _ _ _ _ (by omega) (by omega)]
          rfl

def fastTag (w : Word) := if w = [] then 1 else 2 + digit 18 0 9 false w

theorem tagEq {w : Word} (hw : Legal w) : fastTag w = tag w := by
  have eq : letters = branch 18 0 9 false := by
    have same : (fun v : Word => decide (v.getLast? = some false)) = keep false := by
      funext v
      cases v <;> rfl
    rw [letters,branch,same]
  cases w with
  | nil => rfl
  | cons b w =>
    have h := letters_mem.mpr ⟨hw,by simp⟩
    rw [eq] at h
    rw [fastTag,ite_eq_right (by simp),tag,eq,index _ _ _ _ (by decide) (by decide) h]

end PayShard
