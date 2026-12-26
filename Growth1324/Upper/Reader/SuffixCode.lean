import Growth1324.Upper.Reader.LocalInequalities

open Contour Sites Ledger
namespace Encoding

def Nested (u v : Word) := ∃ p : Word, v = p ++ true::u

theorem growNested {s : Stack} (a : s.Pairwise Nested) (b : Bool) :
    (grow b s).Pairwise Nested := by
  apply List.pairwise_map.mpr
  apply a.imp
  rintro u v ⟨p,rfl⟩
  exact ⟨p,by simp⟩

theorem nested {s} (h : Reach s) : s.Pairwise Nested := by
  induction h with
  | nil => exact .nil
  | up _ ih =>
    refine List.pairwise_cons.mpr ⟨?_,(growNested ih true).filter _⟩
    intro w hw
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hw).1
    exact ⟨v,rfl⟩
  | @down s _ ih =>
    apply growNested
    cases s with
    | nil => exact .nil
    | cons v s => exact (List.pairwise_cons.mp ih).2

theorem pushSuffix (s : Stack) : suffix (push s) = suffix s ++ [true] := by
  unfold suffix push grow
  rw [List.getLast?_cons,List.getLast?_map]
  cases s.getLast? <;> rfl

theorem closeMany (u v : Word) (s : Stack) :
    suffix (C (u::v::s)) = suffix (u::v::s) ++ [false] := by
  change suffix (grow false (v::s)) = _
  unfold suffix grow
  rw [List.getLast?_map,List.getLast?_cons_cons,List.getLast?_cons]
  rfl

theorem closeOne (u : Word) (P : Word → ℕ) :
    suffix (C [u]) = [] ∧ onClose P [u] = P u := by
  exact ⟨rfl,rfl⟩

theorem popYoungest (u v : Word) (s : Stack) (P : Word → ℕ)
    (h : Reach (u::v::s)) :
    onClose P (u::v::s) = P u ∧ ∃ p : Word, suffix (u::v::s) = p ++ true::u
    := by
  refine ⟨rfl,?_⟩
  have m : (v::s).getLast? ≠ none := by simp
  obtain ⟨w,e⟩ := Option.ne_none_iff_exists'.mp m
  obtain ⟨p,k⟩ := (List.pairwise_cons.mp (nested h)).1 w (List.mem_of_getLast? e)
  exact ⟨true::p,by simp [suffix,e,k]⟩

theorem boundaryIff {s} (h : Reach s) :
    Boundary s ↔ suffix s = [] ∨ (suffix s).getLast? = some false := by
  refine ⟨suffixClose s,?_⟩
  cases h with
  | nil => exact fun _ ↦ emptyBoundary
  | down _ => exact fun _ ↦ closed _
  | up h =>
    rcases openCases (fun _ ↦ 0) h with ⟨_,x⟩ | ⟨a,w,_,_,_,x⟩
    · simp [x,pushSuffix]
    · simp [x,pushSuffix]

theorem nextPending {a : Stack} {w : Word} (h : Reach (a ++ [w])) :
    ∃ p : Word, w = p ++ suffix a := by
  cases e : a.getLast? with
  | none =>
    exact ⟨w,by simp [suffix,e]⟩
  | some u =>
    obtain ⟨p,k⟩ := (List.pairwise_append.mp (nested h)).2.2 u
      (List.mem_of_getLast? e) w List.mem_cons_self
    exact ⟨p,by simp [suffix,e,k]⟩

/-- In the second branch the suffix starts at the next pending opening.
When a is empty that opening is the one just appended. -/
theorem update {s} (h : Reach s) (P : Word → ℕ) :
    (onOpen P s = 0 ∧ suffix (O s) = suffix s ++ [true] ∧ size (suffix s) < 10) ∨
    ∃ a w p, s = a ++ [w] ∧ suffix s = true::w ∧ w = p ++ suffix a ∧
      size w = 9 ∧ onOpen P s = P (w ++ [true]) ∧ suffix (O s) = suffix a ++ [true] := by
  rcases openCases P h with ⟨z,q⟩ | ⟨a,w,rfl,k,f,o⟩
  · have limit {u} (a : Reach u) : size (suffix u) ≤ 10 := by
      obtain ⟨t,_,_,rfl⟩ := represent a
      unfold suffix
      cases e : (keep t).getLast? with
      | none => exact Nat.zero_le _
      | some w =>
        have m := List.mem_of_getLast? e
        have y : size w < 10 := of_decide_eq_true (List.mem_filter.mp m).2
        change size (true::w) ≤ 10
        simp [size] at y ⊢
        omega
    have b := limit (Reach.up h)
    rw [q,pushSuffix,sizeO] at b
    exact Or.inl ⟨z,by rw [q,pushSuffix],b⟩
  obtain ⟨p,hp⟩ := nextPending h
  exact Or.inr ⟨a,w,p,rfl,by simp [suffix],hp,k,f,by rw [o,pushSuffix]⟩

end Encoding
