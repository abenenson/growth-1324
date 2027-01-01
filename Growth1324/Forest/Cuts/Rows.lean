module

public import Growth1324.Forest.Cuts.Marks

@[expose] public section

/-! Decompose an arbitrary row at the first letter or its first return.
The restriction on the open constructor resolves even adjacent free letters. -/
namespace Growth1324.Forest.Cuts
open Trace

variable {w u v : Bits} {x : Bool} {l r : Marks}

theorem plain_iff : none ∉ marks x w ↔ ∀ i, w[i]? = some x → ∃ j, Mate w x i j := by
  constructor
  · intro h i e
    by_contra bad
    exact h (List.mem_iff_getElem?.mpr ⟨_, (marks_iff (occ_iff.mpr ⟨e, rfl⟩)).mpr bad⟩)
  · intro f h
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h
    have lt := (List.getElem?_eq_some_iff.mp hk).choose
    rw [marks_length] at lt
    obtain ⟨i, hi⟩ := occ_exists lt
    exact (marks_iff hi).mp hk (f i (occ_iff.mp hi).1)

theorem plain_balanced (h : Balanced w) (x : Bool) : none ∉ marks x w := by
  rw [plain_iff]
  cases x
  · exact h.paired.2
  · exact h.paired.1

theorem safe_left (h : none ∉ marks true u) (v : Bits) : Safe u v := by
  intro i j p hi
  have e := p.ends.1
  rw [List.getElem?_append_left hi] at e
  obtain ⟨k, q⟩ := plain_iff.mp h i e
  have a := pair_shift [] v (show Pair u i k from q)
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at a
  rw [p.unique_close a]
  exact Pair.bound q

theorem safe_right (u : Bits) (h : none ∉ marks false v) : Safe u v := by
  intro i j p hi
  by_contra hj
  have e := p.ends.2.1
  rw [List.getElem?_append_right (by omega)] at e
  obtain ⟨k, q⟩ := plain_iff.mp h _ e
  have a := pair_shift u [] (show Pair v k (j-u.length) from q)
  rw [List.append_nil, Nat.add_sub_of_le (by omega)] at a
  have := p.unique_open a
  omega

@[simp] theorem marks_nil (x : Bool) : marks x [] = [] := rfl

@[simp] theorem marks_one (x y : Bool) :
    marks x [y] = if x = y then [none] else [] := by
  by_cases e : x = y
  · subst y
    rw [ite_eq_left rfl]
    have h : (marks x [x])[0]? = some none := by
      apply (marks_iff (show Occ [x] x 0 0 from ⟨[], [], rfl, rfl, rfl⟩)).mpr
      rintro ⟨j, hj⟩
      cases x
      · exact Nat.not_lt_zero _ (Pair.lt hj)
      · have a := Pair.lt hj
        have b := Pair.bound hj
        simp at b
        omega
    have len := marks_length x [x]
    generalize marks x [x] = z at h len ⊢
    cases z with
    | nil => simp_all
    | cons a l => simp_all
  · rw [ite_eq_right e, ← List.length_eq_zero_iff, marks_length]
    simp [Ne.symm e]

def tree (v : Bits) : Bits := true :: (v ++ [false])

theorem tree_root (h : Balanced v) :
    Pair (tree v) 0 (v.length+1) ∧ interior (tree v) 0 (v.length+1) = v := by
  have e : interior (tree v) 0 (v.length+1) = v := by simp [interior, tree]
  exact ⟨pair_iff.mpr ⟨by omega, rfl, by simp [tree], e.symm ▸ h⟩, e⟩

theorem tree_balanced (h : Balanced v) : Balanced (tree v) := by
  have p := (tree_root h).1
  have z : height (tree v) 0 = 0 := by simp [height, balance]
  have len : (tree v).length = v.length+1+1 := by simp [tree]
  rw [balanced_iff, len]
  have b := p.back
  refine ⟨by omega, ?_⟩
  intro k hk
  by_cases a : 0 < k ∧ k ≤ v.length+1
  · have := p.above k a.1 a.2
    omega
  · rcases (show k = 0 ∨ k = v.length+1+1 by omega) with rfl | rfl <;> omega

theorem tree_head (h : Balanced v) :
    ∃ s, marks true (tree v) = some v :: s ∧ s.length = v.count true := by
  obtain ⟨p, e⟩ := tree_root h
  have a := (pair_marks p).1
  rw [e, List.take_zero, List.count_nil] at a
  have b := marks_length true (tree v)
  generalize marks true (tree v) = z at a b ⊢
  cases z with
  | nil => simp_all
  | cons m s => exact ⟨s, by simpa using a, by simpa [tree, List.count_append] using b⟩

theorem tree_close_head (h : Balanced v) :
    ∃ t s, marks false (tree v) = some t :: s := by
  have a := plain_balanced (tree_balanced h) false
  have b := marks_length false (tree v)
  generalize marks false (tree v) = z at a b ⊢
  cases z with
  | nil => simp_all [tree, List.count_append]
  | cons m s => cases m <;> simp_all

inductive Row : Bits → Marks → Marks → Prop
  | nil : Row [] [] []
  | close {w : Bits} {l r : Marks} : Row w l r → Row (false :: w) l (none :: r)
  | free {w : Bits} {l r : Marks} : none ∉ r → Row w l r → Row (true :: w) (none :: l) r
  | block {v w : Bits} {l r : Marks} : Balanced v → Row w l r →
      Row (tree v ++ w) (marks true (tree v) ++ l) (marks false (tree v) ++ r)

theorem Row.spec (h : Row w l r) : marks true w = l ∧ marks false w = r := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @close w _ _ _ ih =>
    have s := safe_left (u := [false]) (by simp) w
    simpa [ih] using And.intro (s.marks_append true) (s.marks_append false)
  | @free w _ _ a _ ih =>
    have s := safe_right [true] (v := w) (by rw [ih.2]; exact a)
    simpa [ih] using And.intro (s.marks_append true) (s.marks_append false)
  | @block v w _ _ h _ ih =>
    have s := safe_left (plain_balanced (tree_balanced h) true) w
    simp only [s.marks_append, ih, and_self]

theorem row (w : Bits) : Row w (marks true w) (marks false w) := by
  suffices ∃ l r, Row w l r by
    obtain ⟨l, r, h⟩ := this
    rw [h.spec.1, h.spec.2]
    exact h
  generalize en : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    cases w with
    | nil => exact ⟨_, _, .nil⟩
    | cons x w =>
      rw [List.length_cons] at en
      obtain ⟨l, r, a⟩ := ih w.length (by omega) w rfl
      cases x with
      | false => exact ⟨_, _, .close a⟩
      | true =>
        by_cases p : ∃ j, Pair (true :: w) 0 j
        · obtain ⟨j, p⟩ := p
          obtain ⟨_, _, e, b⟩ := pair_iff.mp p
          obtain ⟨l', r', eq, _, len⟩ := occ_iff.mpr ⟨e, rfl⟩
          cases l' with
          | nil => simp at eq
          | cons x v =>
            rw [List.cons_append] at eq
            obtain ⟨rfl, rfl⟩ := List.cons.inj eq
            simp [← len, interior] at b
            simp only [List.length_append, List.length_cons] at en
            obtain ⟨l₁, r₁, h⟩ := ih r'.length (by omega) r' rfl
            exact ⟨marks true (tree v) ++ l₁, marks false (tree v) ++ r₁,
              by simpa [tree] using Row.block b h⟩
        · have s : Safe [true] w := by
            intro i j q hi
            have : i = 0 := by simpa using hi
            subst i
            exact (p ⟨j, q⟩).elim
          have b : none ∉ marks false (true :: w) := by
            apply plain_iff.mpr
            intro j e
            by_contra bad
            exact Nat.not_lt_zero _ (unmatched_order (i := 0) ⟨rfl, p⟩ ⟨e, bad⟩)
          have eq := s.marks_append false
          simp [a.spec] at eq
          exact ⟨_, _, .free (eq ▸ b) a⟩

end Growth1324.Forest.Cuts
