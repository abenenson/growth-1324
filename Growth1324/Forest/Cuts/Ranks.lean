module

public import Growth1324.Forest.Cuts.Forest

@[expose] public section

/-! # Occurrence ranks and gaps

Prefix counts locate occurrences inside a matched pair. An unmatched mark
cannot interrupt those interior occurrences, giving the open and close gap bounds.
-/

namespace Growth1324.Forest.Cuts
open Trace

abbrev rank (w : Bits) (x : Bool) (i : Nat) := (w.take i).count x

variable {w v : Bits} {x : Bool} {i j k l : Nat} {m₁ m₂ m₃ : Marks}

theorem rank_mono (w : Bits) (x : Bool) (h : i ≤ j) : rank w x i ≤ rank w x j := by
  have e := congrArg (List.count x) (List.take_append_drop i (w.take j))
  rw [List.count_append, List.take_take, Nat.min_eq_left h] at e
  exact Nat.le.intro e

theorem rank_step (e : w[i]? = some x) : rank w x (i+1) = rank w x i + 1 := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp e
  unfold rank
  rw [← List.take_concat_get' w i hi, hx, List.count_append]
  simp

theorem rank_lt_cut (h : Occ w x k i) : k < rank w x j ↔ i < j := by
  obtain ⟨e, rfl⟩ := occ_iff.mp h
  constructor
  · exact fun a => lt_of_not_ge fun b => (rank_mono w x b).not_gt a
  · intro a
    change rank w x i + 1 ≤ rank w x j
    rw [← rank_step e]
    exact rank_mono w x a

theorem rank_interval (p : Pair w i j) :
    w.take (i+1) ++ interior w i j = w.take j := by
  have a := List.drop_take_append_drop w (i+1) (j-(i+1))
  rw [Nat.add_sub_of_le p.lt] at a
  suffices w.take (i+1) ++ interior w i j ++ w.drop j = w.take j ++ w.drop j from
    List.append_cancel_right this
  rw [List.append_assoc, interior, a, List.take_append_drop, List.take_append_drop]

theorem interval_count (p : Pair w i j) :
    rank w true j = rank w true i + 1 + (interior w i j).count true ∧
    rank w false j = rank w false i + (interior w i j).count false := by
  have h : rank w false (i+1) = rank w false i := by
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp p.ends.1
    unfold rank
    rw [← List.take_concat_get' w i hi, e, List.count_append]
    simp
  have q (x : Bool) : rank w x j = rank w x (i+1) + (interior w i j).count x := by
    unfold rank
    rw [← rank_interval p, List.count_append]
  rw [q true, q false, h, rank_step p.ends.1]
  exact ⟨rfl, rfl⟩

theorem inside (p : Pair w i j) (h : Occ w x k l)
    (lo : rank w x (i+1) ≤ k) (hi : k < rank w x j) :
    ∃ t, Mate w x l t ∧ i < min l t ∧ max l t < j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le lo
  have lt : n < (interior w i j).count x := by
    unfold rank at hi
    rw [← rank_interval p, List.count_append] at hi
    omega
  obtain ⟨s, hs⟩ := occ_exists lt
  have bb := (pair_iff.mp p).2.2.2
  obtain ⟨t, ht⟩ := plain_iff.mp (plain_balanced bb x) s (occ_iff.mp hs).1
  have eq : w.take (i+1) ++ interior w i j ++ w.drop j = w := by
    rw [rank_interval p, List.take_append_drop]
  have a := occ_shift (w.take (i+1)) (w.drop j) hs
  rw [eq] at a
  have e := occ_unique h a
  have len := congrArg List.length (rank_interval p)
  have bound := p.bound
  have ij := p.lt
  rw [List.length_append, List.length_take, List.length_take,
    Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at len
  have len' : (w.take (i+1)).length = i+1 := by simp [Nat.min_eq_left (by omega : i+1 ≤ w.length)]
  refine ⟨(w.take (i+1)).length+t, ?_, ?_, ?_⟩
  · rw [e]
    cases x
    · have q := pair_shift (w.take (i+1)) (w.drop j) (show Pair (interior w i j) t s from ht)
      rwa [eq] at q
    · have q := pair_shift (w.take (i+1)) (w.drop j) (show Pair (interior w i j) s t from ht)
      rwa [eq] at q
  · omega
  · cases x <;> have := Pair.lt ht <;> have := Pair.bound ht <;> omega

theorem open_gap (e : marks true w = m₁ ++ some v :: (m₂ ++ none :: m₃)) :
    v.count true ≤ m₂.length := by
  have h : (marks true w)[m₁.length]? = some (some v) := by simp [e]
  have g : (marks true w)[m₁.length+1+m₂.length]? = some none := by
    rw [e, Nat.add_assoc, Nat.add_comm 1]
    simp
  have a := (List.getElem?_eq_some_iff.mp h).choose
  have b := (List.getElem?_eq_some_iff.mp g).choose
  rw [marks_length] at a b
  obtain ⟨i, hi⟩ := occ_exists a
  obtain ⟨l, hl⟩ := occ_exists b
  obtain ⟨j, p, eq⟩ := (marks_iff hi).mp h
  change Pair w i j at p
  rw [min_eq_left p.lt.le, max_eq_right p.lt.le] at eq
  have q := (interval_count p).1
  rw [eq] at q
  have d := (occ_iff.mp hi).2
  change rank w true i = _ at d
  by_contra bad
  obtain ⟨t, ht, _⟩ := inside p hl (by rw [rank_step p.ends.1]; omega) (by omega)
  exact (marks_iff hl).mp g ⟨t, ht⟩

theorem close_gap (e : marks false w = m₁ ++ none :: (m₂ ++ some v :: m₃)) :
    v.count false ≤ m₂.length := by
  have h : (marks false w)[m₁.length]? = some none := by simp [e]
  have g : (marks false w)[m₁.length+1+m₂.length]? = some (some v) := by
    rw [e, Nat.add_assoc, Nat.add_comm 1]
    simp
  have a := (List.getElem?_eq_some_iff.mp h).choose
  have b := (List.getElem?_eq_some_iff.mp g).choose
  rw [marks_length] at a b
  obtain ⟨l, hl⟩ := occ_exists a
  obtain ⟨j, hj⟩ := occ_exists b
  obtain ⟨i, p, eq⟩ := (marks_iff hj).mp g
  change Pair w i j at p
  rw [min_eq_right p.lt.le, max_eq_left p.lt.le] at eq
  have q := (interval_count p).2
  rw [eq] at q
  have d := (occ_iff.mp hj).2
  change rank w false j = _ at d
  have q' := congrArg (List.count false) (rank_interval p)
  rw [List.count_append, eq] at q'
  change rank w false (i+1) + _ = rank w false j at q'
  by_contra bad
  obtain ⟨t, ht, _⟩ := inside p hl (by omega) (by omega)
  exact (marks_iff hl).mp h ⟨t, ht⟩

end Growth1324.Forest.Cuts
