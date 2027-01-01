module

public import Growth1324.Forest.Bundle.Projection

@[expose] public section

/-! Local restrictions and recovery from the three rows alone. -/

namespace Growth1324.Forest.Bundle
open Letter

def Adj (x y : Letter) : Prop :=
  (y = b → x = a ∨ x = b) ∧ (x = c → y = c ∨ y = d)

def Bundled (w : Letters) : Prop :=
  ∀ i x y, w[i]? = some x → w[i+1]? = some y → Adj x y

variable {w : Letters} {x : Letter} {i j : Nat}

theorem bundled_nil : Bundled [] := by simp [Bundled]

theorem Bundled.tail (h : Bundled (x :: w)) : Bundled w :=
  fun i => h (i+1)

theorem Bundled.cons (h : Bundled w) (adj : ∀ y, w[0]? = some y → Adj x y) :
    Bundled (x :: w) := by
  intro n z y hz hy
  cases n with
  | zero =>
    have e : x = z := Option.some.inj hz
    exact e ▸ adj y hy
  | succ n => exact h n z y hz hy

theorem Bundled.factor {l r : Letters} (h : Bundled (l ++ w ++ r)) : Bundled w := by
  induction l with
  | cons x l ih => exact ih h.tail
  | nil =>
    intro i x y hx hy
    have lt := (List.getElem?_eq_some_iff.mp hy).1
    apply h i x y
    · simpa only [List.nil_append, List.getElem?_append_left (show i < w.length by omega)] using hx
    · simpa only [List.nil_append, List.getElem?_append_left lt] using hy

/-- Every noninitial b has a first-row letter immediately before it. -/
theorem Bundled.before_b (h : Bundled w) (hb : w[i+1]? = some b) :
    (w[i]? = some a ∨ w[i]? = some b) ∧ cut left w (i+1) = cut left w i + 1 := by
  have lt := (List.getElem?_eq_some_iff.mp hb).1
  have hx := List.getElem?_eq_getElem (show i < w.length by omega)
  rcases (h i _ _ hx hb).1 rfl with e | e <;>
    rw [e] at hx <;> rw [cut_step left hx]
  · exact ⟨Or.inl hx, rfl⟩
  · exact ⟨Or.inr hx, rfl⟩

/-- If there is any first-row letter after a d, the next one is an open. -/
theorem Bundled.next_open (h : Bundled w) (hd : w[j]? = some d)
    (lt : cut left w j < (row left w).length) :
    (row left w)[cut left w j]? = some true := by
  have hx := List.getElem?_eq_getElem lt
  cases e : (row left w)[cut left w j] with
  | true => exact hx.trans (congrArg some e)
  | false =>
    obtain ⟨k, y, hy, he, eq⟩ := lift_at (hx.trans (congrArg some e))
    have jk : j < k := lt_of_not_ge fun le => by
      rcases le.eq_or_lt with rfl | l
      · simp [hd] at hy
        subst y
        contradiction
      · exact (cut_lt hy he l).ne eq
    have yb : y = b := by cases y <;> simp_all only [left, reduceCtorEq, Option.some.injEq]
    subst y
    obtain _ | k := k
    · omega
    have step := (h.before_b hy).2
    have := cut_mono left w (show j ≤ k by omega)
    omega

/-- Dually, the last second-row letter before an a, when present, is a close. -/
theorem Bundled.prev_close (h : Bundled w) (ha : w[i]? = some a)
    (pos : 0 < cut right w i) :
    (row right w)[cut right w i - 1]? = some false := by
  have bd := cut_bound right w i
  have hx := List.getElem?_eq_getElem (show cut right w i - 1 < (row right w).length by omega)
  cases e : (row right w)[cut right w i - 1] with
  | false => exact hx.trans (congrArg some e)
  | true =>
    obtain ⟨k, y, hy, he, eq⟩ := lift_at (hx.trans (congrArg some e))
    have ki : k < i := lt_of_not_ge fun le => by
      have := cut_mono right w le
      omega
    have yc : y = c := by cases y <;> simp_all only [right, reduceCtorEq, Option.some.injEq]
    subst y
    have hi := (List.getElem?_eq_some_iff.mp ha).1
    have hz := List.getElem?_eq_getElem (show k+1 < w.length by omega)
    have ne : k+1 ≠ i := by
      rintro rfl
      simpa using (h k _ _ hy ha).2 rfl
    have mono := cut_mono right w (show k+1+1 ≤ i by omega)
    rcases (h k _ _ hy hz).2 rfl with ez | ez <;> rw [ez] at hz <;>
      rw [cut_step right hz, cut_step right hy] at mono <;>
      change cut right w k + 1 + 1 ≤ cut right w i at mono <;> omega

theorem Bundled.initial_b (h : Bundled w) (hb : (row left w)[0]? = some false) :
    w[0]? = some b := by
  obtain ⟨k, y, hy, he, eq⟩ := lift_at hb
  have yb : y = b := by cases y <;> simp_all only [left, reduceCtorEq, Option.some.injEq]
  subst y
  cases k with
  | zero => exact hy
  | succ k =>
    have := (h.before_b hy).2
    omega

theorem Bundled.initial_c (h : Bundled (c :: w)) :
    (row join (c :: w))[0]? ≠ some true := by
  induction w with
  | nil => simp [row, List.filterMap_cons, join]
  | cons y w ih =>
    rcases (h 0 c y rfl rfl).2 rfl with rfl | rfl
    · exact ih h.tail
    · exact Bool.false_ne_true ∘ Option.some.inj

/-- Called only on a nonempty word. If the shuffle is empty, all remaining
letters after the forced initial closes are terminal second-row opens. -/
def firstLetter (t : Triple) : Letter :=
  if t.first[0]? = some false then b else if t.shuffle[0]? = some true then a
  else if t.second[0]? = some false then d else c

theorem Bundled.first (h : Bundled (x :: w)) : firstLetter (project (x :: w)) = x := by
  cases x with
  | a => rfl
  | b => rfl
  | c =>
    have nb : (row left (c :: w))[0]? ≠ some false := fun e => by
      have := h.initial_b e
      simp at this
    unfold firstLetter project
    rw [ite_eq_right nb, ite_eq_right h.initial_c]
    rfl
  | d =>
    have nb : (row left (d :: w))[0]? ≠ some false := fun e => by
      have := h.initial_b e
      simp at this
    unfold firstLetter project
    rw [ite_eq_right nb]
    rfl

theorem recover {u v : Letters} (hu : Bundled u) (hv : Bundled v)
    (eq : project u = project v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons x v => cases x <;> simp [project, row, List.filterMap_cons, left, right, join] at eq
  | cons x u ih =>
    cases v with
    | nil => cases x <;> simp [project, row, List.filterMap_cons, left, right, join] at eq
    | cons y v =>
      have e := hu.first.symm.trans ((congrArg firstLetter eq).trans hv.first)
      subst y
      congr 1
      apply ih hu.tail hv.tail
      cases x <;> simpa [project, row, List.filterMap_cons, left, right, join] using eq

end Growth1324.Forest.Bundle
