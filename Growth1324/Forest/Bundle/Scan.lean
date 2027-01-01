module

public import Growth1324.Forest.Bundle.Projection

@[expose] public section

/-! The scan uses differences of prefix heights. The cut after the initial
`a` has differences (1,0). Only cuts strictly before the first return count. -/

namespace Growth1324.Forest.Bundle
open Trace Letter

def level (f : View) (w : Letters) (k : Nat) := balance (row f (w.take k))

def Alive (w : Letters) (i k : Nat) : Prop :=
  ∀ t, i < t → t ≤ k → level left w i < level left w t

def Nonreject (w : Letters) : Prop :=
  ∀ i k, w[i]? = some a → i ≤ k → k ≤ w.length → Alive w i k →
    level right w i ≤ level right w k

/-- A close at j with no partner in the segment starting at i. -/
def Exposed (w : Letters) (i j : Nat) : Prop :=
  ∀ p, cut right w i ≤ p → ¬ Pair (row right w) p (cut right w j)

def Bad (w : Letters) (i j : Nat) : Prop :=
  w[i]? = some a ∧ w[j]? = some d ∧ i < j ∧ Alive w i (j+1) ∧ Exposed w i j

variable {w : Letters} {i j k : Nat}

theorem level_cut (f : View) (w : Letters) (k : Nat) :
    level f w k = height (row f w) (cut f w k) := by
  rw [height, cut_take, level]

theorem level_step (f : View) {x : Letter} (h : w[i]? = some x) :
    level f w (i+1) = level f w i + balance (f x).toList := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  unfold level row
  rw [← List.take_concat_get' w i hi, List.filterMap_append, balance_append]
  cases e : f w[i] <;> simp [e]

theorem alive_iff_pending (ha : w[i]? = some a) (ik : i < k) :
    Alive w i k ↔ Pending (row left w) (cut left w i) (cut left w k) := by
  constructor
  · intro act
    refine ⟨project_at ha rfl, cut_lt (v := true) ha rfl ik, ?_⟩
    intro q hq p
    obtain ⟨r, x, hx, ex, rfl⟩ := lift_at p.ends.2.1
    have ir : i < r := lt_of_not_ge fun h => (cut_mono left w h).not_gt p.lt
    have rk : r < k := lt_of_not_ge fun h => (cut_mono left w h).not_gt hq
    have h := act (r+1) (by omega) rk
    rw [level_cut, level_cut, cut_step left hx, ex] at h
    change height (row left w) _ < height (row left w) (cut left w r + 1) at h
    rw [p.back] at h
    omega
  · intro pend t it tk
    rw [level_cut, level_cut]
    exact pend.above (cut_bound _ _ _) _ (cut_lt (v := true) ha rfl it) (cut_mono _ _ tk)

theorem exposed_negative (hd : w[j]? = some d) (ij : i < j) (ex : Exposed w i j) :
    level right w (j+1) < level right w i := by
  rw [level_cut, level_cut, cut_step right hd]
  change height (row right w) (cut right w j + 1) < _
  have hc := project_at (f := right) (v := false) hd rfl
  by_contra h
  have le := cut_mono right w ij.le
  rcases le.eq_or_lt with eq | lt
  · rw [eq] at h
    have step := (height_step _ (List.getElem?_eq_some_iff.mp hc).1).resolve_left
      (by simp [hc])
    omega
  · obtain ⟨p, hp, m⟩ := close_from hc lt (by omega)
    exact ex p hp m

theorem nonreject_iff : Nonreject w ↔ ¬ ∃ i j, Bad w i j := by
  constructor
  · rintro pass ⟨i, j, ha, hd, ij, act, ex⟩
    have neg := exposed_negative hd ij ex
    have le := pass i (j+1) ha (by omega) (List.getElem?_eq_some_iff.mp hd).1 act
    omega
  · intro good i k ha
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro ik hj act
      rcases ik.eq_or_lt with eq | lt
      · rw [eq]
        omega
      obtain _ | j := k
      · omega
      have prev := ih j (by omega) (by omega) (by omega) (fun t ht tj => act t ht (by omega))
      have hj' : j < w.length := hj
      have step := level_step right (List.getElem?_eq_getElem (show j < w.length from hj))
      cases e : w[j] with
      | a | b | c =>
        rw [e] at step
        simp [right, balance] at step
        omega
      | d =>
        have hd : w[j]? = some d := (List.getElem?_eq_getElem hj').trans (congrArg some e)
        have lt : i < j := lt_of_le_of_ne (by omega) (by rintro rfl; simp [ha] at hd)
        by_contra low
        apply good
        refine ⟨i, j, ha, hd, lt, act, ?_⟩
        intro p ip m
        obtain ⟨r, x, hx, he, rfl⟩ := lift_at m.ends.1
        have ir : i ≤ r := le_of_not_gt fun h => ip.not_gt (cut_lt hx he h)
        have rj : r < j := lt_of_not_ge fun h => (cut_mono right w h).not_gt m.lt
        have earlier := ih r (by omega) ir (by omega) (fun t ht tr => act t ht (by omega))
        rw [level_cut, level_cut, cut_step right hd] at low
        change ¬ height (row right w) (cut right w i) ≤ height (row right w) (cut right w j + 1) at low
        rw [m.back] at low
        rw [level_cut, level_cut] at earlier
        exact low earlier

theorem level_shift (f : View) (l w r : Letters) (hk : k ≤ w.length) :
    level f (l ++ w ++ r) (l.length+k) = balance (row f l) + level f w k := by
  unfold level row
  rw [List.append_assoc, List.take_length_add_append, List.take_append_of_le_length hk,
    List.filterMap_append, balance_append]

theorem Nonreject.factor {l r : Letters} (h : Nonreject (l ++ w ++ r)) : Nonreject w := by
  intro i k ha ik hk act
  have hi := (List.getElem?_eq_some_iff.mp ha).1
  have pos : (l ++ w ++ r)[l.length+i]? = some a := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi, ha]
  have le := h _ (l.length+k) pos (by omega) (by simp only [List.length_append]; omega)
  have shifted : Alive (l ++ w ++ r) (l.length+i) (l.length+k) := by
    intro t it tk
    rw [show t = l.length + (t-l.length) by omega, level_shift _ _ _ _ hi.le,
      level_shift _ _ _ _ (by omega)]
    have := act (t-l.length) (by omega) (by omega)
    omega
  specialize le shifted
  rw [level_shift _ _ _ _ hi.le, level_shift _ _ _ _ hk] at le
  omega

theorem Nonreject.append {u v : Letters} (hu : Nonreject u) (hv : Nonreject v)
    (b₁ : Balanced (row left u)) : Nonreject (u ++ v) := by
  intro i k ha ik hk act
  rw [List.length_append] at hk
  have pref (f : View) (n : Nat) (hn : n ≤ u.length) :
      level f (u ++ v) n = level f u n := by
    rw [level, List.take_append_of_le_length hn, level]
  by_cases hi : i < u.length
  · have bound : k ≤ u.length := by
      by_contra h
      have ht := act u.length hi (by omega)
      rw [pref _ _ hi.le, pref _ _ le_rfl, level_cut, level_cut, cut_end] at ht
      obtain ⟨z, pos⟩ := (balanced_iff _).mp b₁
      have := pos _ (cut_bound left u i)
      omega
    rw [pref _ _ hi.le, pref _ _ bound]
    rw [List.getElem?_append_left hi] at ha
    apply hu _ _ ha ik bound
    intro t it tk
    have ht := act t it tk
    rwa [pref _ _ hi.le, pref _ _ (by omega)] at ht
  · have suff (f : View) (n : Nat) (hn : u.length ≤ n) :
        level f (u ++ v) n = balance (row f u) + level f v (n-u.length) := by
      unfold level row
      rw [List.take_append, List.take_of_length_le hn, List.filterMap_append, balance_append]
    rw [List.getElem?_append_right (by omega)] at ha
    have sub : Alive v (i-u.length) (k-u.length) := by
      intro t it tk
      have ht := act (u.length+t) (by omega) (by omega)
      rw [suff _ _ (by omega), suff _ _ (by omega), Nat.add_sub_cancel_left] at ht
      omega
    have le := hv _ _ ha (by omega) (by omega) sub
    rw [suff _ _ (by omega), suff _ _ (by omega)]
    omega

end Growth1324.Forest.Bundle
