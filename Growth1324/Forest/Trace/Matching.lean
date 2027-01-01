module

public import Growth1324.Forest.Trace.Path
public import Mathlib.Data.List.TakeDrop

@[expose] public section

/-!
# Matching in a partial contour

Positions of letters are zero-based. Cut k precedes position k, so a pair
(i,j) includes the letters at i and j and spans cuts i through j+1.
The height at a cut counts opens minus closes, without clipping negative
values. The stack interpretation of the first return is proved in Stack.
-/

namespace Growth1324.Forest.Trace

def balance (w : Bits) : Int := (w.count true : Int) - (w.count false : Int)

def height (w : Bits) (k : Nat) : Int := balance (w.take k)

def Balanced (w : Bits) : Prop :=
  w.count true = w.count false ∧
  ∀ k ≤ w.length, (w.take k).count false ≤ (w.take k).count true

def interior (w : Bits) (i j : Nat) : Bits := (w.drop (i+1)).take (j-(i+1))

/-- A strict excursion above the starting level, ending at its first return. -/
structure Pair (w : Bits) (i j : Nat) : Prop where
  lt : i < j
  bound : j < w.length
  back : height w (j+1) = height w i
  above : ∀ k, i < k → k ≤ j → height w i < height w k

theorem balance_append (u v : Bits) : balance (u ++ v) = balance u + balance v := by
  simp only [balance, List.count_append]
  omega

theorem height_shift (l w r : Bits) {k : Nat} (hk : k ≤ w.length) :
    height (l ++ w ++ r) (l.length + k) = balance l + height w k := by
  rw [height, List.append_assoc, List.take_length_add_append,
    List.take_append_of_le_length hk, balance_append]
  rfl

theorem height_drop (w : Bits) {i : Nat} (hi : i ≤ w.length) (k : Nat) :
    height w (i+k) = height w i + height (w.drop i) k := by
  have h : (w.take i).length = i := by simp [Nat.min_eq_left hi]
  conv =>
    lhs
    unfold height
    rw [← List.take_append_drop i w, show i+k = (w.take i).length+k by rw [h],
      List.take_length_add_append, balance_append]
  rfl

theorem height_step (w : Bits) {i : Nat} (hi : i < w.length) :
    (w[i]? = some true ∧ height w (i+1) = height w i + 1) ∨
    (w[i]? = some false ∧ height w (i+1) = height w i - 1) := by
  rw [List.getElem?_eq_getElem hi, height, ← List.take_concat_get' w i hi, balance_append]
  cases w[i] <;> simp [height, balance]
  omega

theorem Pair.ends {w : Bits} {i j : Nat} (p : Pair w i j) :
    w[i]? = some true ∧ w[j]? = some false ∧
    height w (i+1) = height w i + 1 ∧ height w j = height w i + 1 := by
  have a := p.above (i+1) (by omega) p.lt
  have b := p.above j p.lt le_rfl
  have c := p.back
  rcases height_step w (lt_trans p.lt p.bound) with ⟨o, ho⟩ | ⟨_, ho⟩
  · rcases height_step w p.bound with ⟨_, hc⟩ | ⟨cl, hc⟩
    · omega
    · exact ⟨o, cl, ho, by omega⟩
  · omega

theorem balanced_iff (w : Bits) :
    Balanced w ↔ height w w.length = 0 ∧ ∀ k ≤ w.length, 0 ≤ height w k := by
  simp only [Balanced, height, balance, List.take_length]
  constructor <;> rintro ⟨h, a⟩ <;> refine ⟨by omega, ?_⟩ <;>
    intro k hk <;> have := a k hk <;> omega

theorem balanced_interior_iff {w : Bits} {i j : Nat} (lt : i < j) (hj : j < w.length) :
    Balanced (interior w i j) ↔ height w j = height w (i+1) ∧
      ∀ k, i < k → k ≤ j → height w (i+1) ≤ height w k := by
  have len : (interior w i j).length = j-(i+1) := by
    simp only [interior, List.length_take, List.length_drop]
    omega
  have h (k : Nat) (hk : k ≤ j-(i+1)) :
      height w (i+1+k) = height w (i+1) + height (interior w i j) k := by
    rw [height_drop w (show i+1 ≤ w.length by omega)]
    simp only [interior, height, List.take_take]
    congr 3
    omega
  have total := h (j-(i+1)) le_rfl
  rw [show i+1+(j-(i+1)) = j by omega] at total
  rw [balanced_iff, len]
  constructor
  · rintro ⟨z, pos⟩
    refine ⟨by omega, ?_⟩
    intro k a b
    have step := h (k-(i+1)) (by omega)
    rw [show i+1+(k-(i+1)) = k by omega] at step
    have := pos (k-(i+1)) (by omega)
    omega
  · rintro ⟨z, pos⟩
    refine ⟨by omega, ?_⟩
    intro k hk
    have := pos (i+1+k) (by omega) (by omega)
    have := h k hk
    omega

theorem pair_iff {w : Bits} {i j : Nat} :
    Pair w i j ↔ i < j ∧ w[i]? = some true ∧ w[j]? = some false ∧
      Balanced (interior w i j) := by
  constructor
  · intro p
    obtain ⟨o, c, a, b⟩ := p.ends
    refine ⟨p.lt, o, c, (balanced_interior_iff p.lt p.bound).mpr ⟨b.trans a.symm, ?_⟩⟩
    intro k hk kj
    have := p.above k hk kj
    omega
  · rintro ⟨lt, o, c, bal⟩
    obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp c
    obtain ⟨eq, pos⟩ := (balanced_interior_iff lt hj).mp bal
    have a := (height_step w (lt_trans lt hj)).resolve_right (by simp [o])
    have b := (height_step w hj).resolve_left (by simp [c])
    refine ⟨lt, hj, by omega, ?_⟩
    intro k hk kj
    have := pos k hk kj
    omega

theorem Pair.unique_close {w : Bits} {i j k : Nat} (p : Pair w i j) (q : Pair w i k) :
    j = k := by
  have a := p.lt
  have b := q.lt
  have c := p.back
  have d := q.back
  rcases lt_trichotomy j k with e | e | e
  · have := q.above (j+1) (by omega) e
    omega
  · exact e
  · have := p.above (k+1) (by omega) e
    omega

theorem Pair.unique_open {w : Bits} {i j k : Nat} (p : Pair w i j) (q : Pair w k j) :
    i = k := by
  have c := p.back
  have d := q.back
  rcases lt_trichotomy i k with e | e | e
  · have := p.above k e q.lt.le
    omega
  · exact e
  · have := q.above i e p.lt.le
    omega

theorem Pair.noncrossing {w : Bits} {i j k l : Nat} (p : Pair w i j) (q : Pair w k l)
    (ik : i < k) : j < k ∨ l < j := by
  by_cases a : j < k
  · exact Or.inl a
  right
  have b := p.above k ik (by omega)
  have c := p.back
  have d := q.back
  by_contra e
  have ne : j ≠ l := by
    rintro rfl
    omega
  have := q.above (j+1) (by omega) (by omega)
  omega

/-- Outer endpoints first. Touching, equal and disjoint pairs are excluded. -/
def Nested (w : Bits) (i j k l : Nat) : Prop :=
  Pair w i j ∧ Pair w k l ∧ i < k ∧ l < j

theorem nested_iff {w : Bits} {i j k l : Nat} (p : Pair w i j) (q : Pair w k l) :
    Nested w i j k l ↔ i < k ∧ k < j := by
  have := q.lt
  constructor
  · rintro ⟨_, _, a, b⟩
    exact ⟨a, by omega⟩
  · rintro ⟨a, b⟩
    exact ⟨p, q, a, (p.noncrossing q a).resolve_left (by omega)⟩

theorem pair_factor_iff (l w r : Bits) {i j : Nat} (hj : j < w.length) :
    Pair (l ++ w ++ r) (l.length+i) (l.length+j) ↔ Pair w i j := by
  have back := height_shift l w r (show j+1 ≤ w.length from hj)
  rw [← Nat.add_assoc] at back
  constructor
  · intro p
    have lt := p.lt
    have a := height_shift l w r (show i ≤ w.length by omega)
    have b := p.back
    refine ⟨by omega, hj, by omega, ?_⟩
    intro k hk kj
    have := p.above (l.length+k) (by omega) (by omega)
    have := height_shift l w r (show k ≤ w.length by omega)
    omega
  · intro p
    have lt := p.lt
    have a := height_shift l w r (show i ≤ w.length by omega)
    have b := p.back
    refine ⟨by omega, by simp only [List.length_append]; omega, by omega, ?_⟩
    intro k hk kj
    have c := p.above (k-l.length) (by omega) (by omega)
    have d := height_shift l w r (show k-l.length ≤ w.length by omega)
    rw [show l.length+(k-l.length) = k by omega] at d
    omega

end Growth1324.Forest.Trace
