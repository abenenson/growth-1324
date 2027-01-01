module

public import Growth1324.Forest.Cuts.Rows

@[expose] public section

/-! # Recovering a row from its forest

The open and close mark lists determine the row. The gap condition allows
unmatched opens to be inserted while keeping the ordered forest of matched pairs.
-/

namespace Growth1324.Forest.Cuts
open Trace
variable {u v w : Bits} {l r m n : Marks}

theorem Row.unique (h : Row w l r) (g : Row u m n) (a : l = m) (b : r = n) : w = u := by
  induction h generalizing u m n with
  | nil =>
    cases g with
    | nil => rfl
    | close => contradiction
    | free => contradiction
    | block p _ => obtain ⟨_, e, _⟩ := tree_head p; simp [e] at a
  | close _ ih =>
    cases g with
    | nil => contradiction
    | close g => rw [ih g a (List.cons.inj b).2]
    | free f _ => exact (f (by rw [← b]; simp)).elim
    | block p _ => obtain ⟨_, _, e⟩ := tree_close_head p; simp [e] at b
  | free f _ ih =>
    cases g with
    | nil => contradiction
    | close => exact (f (by rw [b]; simp)).elim
    | free _ g => rw [ih g (List.cons.inj a).2 b]
    | block p _ => obtain ⟨_, e, _⟩ := tree_head p; simp [e] at a
  | @block v _ _ _ p _ ih =>
    obtain ⟨_, e, _⟩ := tree_head p
    cases g with
    | nil => simp [e] at a
    | close => obtain ⟨_, _, f⟩ := tree_close_head p; simp [f] at b
    | free => simp [e] at a
    | @block t _ _ _ q g =>
      obtain ⟨_, f, _⟩ := tree_head q
      have vt : v = t := by
        rw [e, f, List.cons_append, List.cons_append] at a
        exact Option.some.inj (List.cons.inj a).1
      subst t
      rw [ih g (List.append_cancel_left a) (List.append_cancel_left b)]

theorem recover_row (a : marks true w = marks true u) (b : marks false w = marks false u) :
    w = u := (row w).unique (row u) a b

def clean (l : Marks) := l.filter Option.isSome

@[simp] theorem clean_nil : clean [] = [] := rfl
@[simp] theorem clean_none : clean (none :: l) = clean l := rfl
@[simp] theorem clean_some : clean (some v :: l) = some v :: clean l := rfl
@[simp] theorem clean_append (l r : Marks) : clean (l ++ r) = clean l ++ clean r :=
  List.filter_append l r

@[simp] theorem plain_clean (l : Marks) : none ∉ clean l := by simp [clean]

theorem clean_id (h : none ∉ l) : clean l = l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp_all

@[simp] theorem clean_balanced (h : Balanced v) (x : Bool) :
    clean (marks x v) = marks x v := clean_id (plain_balanced h x)

theorem clean_length (l : Marks) : (clean l).length + l.count none = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp <;> omega

theorem Row.pairs (h : Row w l r) : (clean l).length = (clean r).length := by
  induction h with
  | nil => rfl
  | close _ ih | free _ _ ih => exact ih
  | block p _ ih => simp [tree_balanced p, (tree_balanced p).1, ih]

def Prefix (w : Bits) := ∀ i ≤ w.length, 0 ≤ height w i

theorem prefix_of_plain (h : none ∉ marks false w) : Prefix w := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => simp [height, balance]
    | succ i =>
      intro hi
      rcases height_step w hi with ⟨_, a⟩ | ⟨c, _⟩
      · have := ih i (by omega) (by omega)
        omega
      · obtain ⟨k, p⟩ := plain_iff.mp h i c
        change Pair w k i at p
        rw [p.back]
        exact ih k (Nat.lt_succ_of_lt p.lt) (by have := p.lt; omega)

/-- A free marker may not interrupt the run of opens inside a matched pair. -/
def Gaps (m : Marks) : Prop :=
  ∀ (a b c : Marks) (v : Bits), m = a ++ some v :: (b ++ none :: c) → v.count true ≤ b.length

theorem Gaps.tail (h : Gaps (l ++ r)) : Gaps r := by
  intro a b c v e
  exact h (l ++ a) b c v (by simp [e])

theorem pull_block (h : Balanced v) (g : Gaps m)
    (e : clean m = marks true (tree v) ++ l) :
    ∃ k t, m = List.replicate k none ++ marks true (tree v) ++ t ∧ clean t = l := by
  obtain ⟨s, hs, len⟩ := tree_head h
  induction m with
  | nil => simp [hs] at e
  | cons a m ih =>
    cases a with
    | none =>
      obtain ⟨k, t, b, c⟩ := ih (Gaps.tail (l := [none]) g) e
      exact ⟨k+1, t, by simp [List.replicate_succ, b], c⟩
    | some w =>
      rw [clean_some, hs, List.cons_append] at e
      obtain ⟨eq, rest⟩ := List.cons.inj e
      obtain rfl := Option.some.inj eq
      have lt : s.length ≤ m.length := by
        have := clean_length m
        rw [rest, List.length_append] at this
        omega
      have plain : none ∉ m.take s.length := by
        intro mem
        obtain ⟨b, c, eq⟩ := List.append_of_mem mem
        have len' := congrArg List.length eq
        simp only [List.length_take, Nat.min_eq_left lt, List.length_append,
          List.length_cons] at len'
        have p := g [] b (c ++ m.drop s.length) w (by
          have z := List.take_append_drop s.length m
          rw [eq, List.append_assoc, List.cons_append] at z
          exact congrArg (some w :: ·) z.symm)
        omega
      have q := congrArg clean (List.take_append_drop s.length m)
      rw [clean_append, clean_id plain, rest] at q
      have a : m.take s.length = s := by
        have p := congrArg (List.take s.length) q
        rw [List.take_left] at p
        have t : (m.take s.length).length = s.length := by simp [Nat.min_eq_left lt]
        rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self] at p
        exact p
      rw [a] at q
      refine ⟨0, m.drop s.length, ?_, List.append_cancel_left q⟩
      have p := List.take_append_drop s.length m
      rw [a] at p
      simp [hs, p]

theorem Row.prepend_free (h : Row w l r) (q : none ∉ r) (k : Nat) :
    Row (List.replicate k true ++ w) (List.replicate k none ++ l) r := by
  induction k with
  | zero => exact h
  | succ k ih => simpa only [List.replicate_succ, List.cons_append] using Row.free q ih

/-- Erase unmatched closes, place the new opens at the specified ranks,
and preserve the same ordered forest on both projections. -/
theorem Row.rebuild (h : Row w l r) (g : Gaps m) (e : clean m = clean l) :
    ∃ p, Row p m (clean r) := by
  induction h generalizing m with
  | nil =>
    induction m with
    | nil => exact ⟨_, .nil⟩
    | cons a m ih =>
      cases a with
      | some => simp at e
      | none =>
        obtain ⟨_, q⟩ := ih (Gaps.tail (l := [none]) g) e
        exact ⟨_, .free (plain_clean _) q⟩
  | close _ ih | free _ _ ih => exact ih g e
  | @block v _ l r p _ ih =>
    rw [clean_append, clean_balanced (tree_balanced p)] at e
    obtain ⟨k, t, rfl, et⟩ := pull_block p g e
    obtain ⟨_, q⟩ := ih g.tail et
    rw [clean_append, clean_balanced (tree_balanced p), List.append_assoc]
    exact ⟨_, (Row.block p q).prepend_free (by simp [plain_balanced (tree_balanced p)]) k⟩

end Growth1324.Forest.Cuts
