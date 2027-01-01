module

public import Growth1324.Forest.Trace.Stack

@[expose] public section

/-! Reversal interchanges opens and closes. A cut k becomes length − k,
while the letter at position i moves to length − (i+1). -/

namespace Growth1324.Forest.Trace

def mirror (w : Bits) : Bits := w.reverse.map Bool.not

def revPos (w : Bits) (i : Nat) : Nat := w.length - (i+1)

theorem mirror_length (w : Bits) : (mirror w).length = w.length := by
  simp [mirror]

theorem mirror_mirror (w : Bits) : mirror (mirror w) = w := by
  simp [mirror, ← List.map_reverse, Function.comp_def]

theorem revPos_twice {w : Bits} {i : Nat} (hi : i < w.length) :
    revPos (mirror w) (revPos w i) = i := by
  rw [revPos, mirror_length, revPos]
  omega

theorem mirror_balance (w : Bits) : balance (mirror w) = -balance w := by
  induction w with
  | nil => simp [mirror, balance]
  | cons x w ih =>
    rw [show mirror (x :: w) = mirror w ++ [!x] by simp [mirror], balance_append, ih]
    cases x <;> simp [balance] <;> omega

theorem mirror_height (w : Bits) {k : Nat} (hk : k ≤ w.length) :
    height (mirror w) k = height w (w.length-k) - balance w := by
  let n := w.length-k
  have split : mirror w = mirror (w.drop n) ++ mirror (w.take n) := by
    conv => lhs; rw [← List.take_append_drop n w]
    simp [mirror]
  have len : (mirror (w.drop n)).length = k := by
    rw [mirror_length, List.length_drop]
    unfold n
    omega
  have b := balance_append (w.take n) (w.drop n)
  rw [List.take_append_drop] at b
  change height (mirror w) k = balance (w.take n) - balance w
  rw [height, split, List.take_append_of_le_length len.ge, ← len, List.take_length,
    mirror_balance]
  omega

theorem mirror_letter {w : Bits} {i : Nat} {x : Bool} (h : w[i]? = some x) :
    (mirror w)[revPos w i]? = some (!x) := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  have bound : revPos w i < w.length := by unfold revPos; omega
  rw [mirror, List.getElem?_map, List.getElem?_reverse bound]
  have at_i (k : Nat) (e : k = i) : w[k]? = some x := e.symm ▸ h
  rw [at_i, Option.map_some]
  unfold revPos
  omega

theorem Pair.reflect {w : Bits} {i j : Nat} (p : Pair w i j) :
    Pair (mirror w) (revPos w j) (revPos w i) := by
  have a := p.lt
  have b := p.bound
  unfold revPos
  refine ⟨by omega, by rw [mirror_length]; omega, ?_, ?_⟩
  · rw [mirror_height w (show w.length - (i+1) + 1 ≤ w.length by omega),
      mirror_height w (show w.length - (j+1) ≤ w.length by omega),
      show w.length - (w.length - (i+1) + 1) = i by omega,
      show w.length - (w.length - (j+1)) = j+1 by omega, p.back]
  · intro k hk ki
    rw [mirror_height w (show w.length - (j+1) ≤ w.length by omega),
      mirror_height w (show k ≤ w.length by omega),
      show w.length - (w.length - (j+1)) = j+1 by omega, p.back]
    have := p.above (w.length-k) (by omega) (by omega)
    omega

theorem pair_mirror_iff {w : Bits} {i j : Nat} (hi : i < w.length) (hj : j < w.length) :
    Pair (mirror w) (revPos w j) (revPos w i) ↔ Pair w i j := by
  refine ⟨fun p => ?_, Pair.reflect⟩
  have q := p.reflect
  rw [revPos_twice hi, revPos_twice hj, mirror_mirror] at q
  exact q

theorem UnmatchedOpen.reflect {w : Bits} {i : Nat} (o : UnmatchedOpen w i) :
    UnmatchedClose (mirror w) (revPos w i) := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp o.1
  refine ⟨mirror_letter o.1, ?_⟩
  rintro ⟨k, p⟩
  have q := p.reflect
  rw [revPos_twice hi, mirror_mirror] at q
  exact o.2 ⟨_, q⟩

theorem UnmatchedClose.reflect {w : Bits} {i : Nat} (c : UnmatchedClose w i) :
    UnmatchedOpen (mirror w) (revPos w i) := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp c.1
  refine ⟨mirror_letter c.1, ?_⟩
  rintro ⟨k, p⟩
  have q := p.reflect
  rw [revPos_twice hi, mirror_mirror] at q
  exact c.2 ⟨_, q⟩

end Growth1324.Forest.Trace
