module

public import Growth1324.Forest.Cuts.Test

@[expose] public section

/-! # Bars on a marked shuffle

Replace each unmatched entry by a bar on the open side. For a legal reading
this preserves legality and leaves the gaps needed to rebuild the row.
-/

namespace Growth1324.Forest.Cuts
open Trace Bundle
variable {z : Triple} {d e l m r : Tape} {v w : Bits} {x : Bool} {a b : Mark}

def bar : Bool × Mark → Bool × Mark
  | (_, none) => (true, none)
  | (x, some v) => (x, some v)

abbrev bars (d : Tape) := d.map bar

theorem bars_counts (d : Tape) :
    clean (side true (bars d)) = clean (side true d) ∧
    side false (bars d) = clean (side false d) ∧
    (side true (bars d)).count none = (side true d).count none + (side false d).count none := by
  induction d with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons p d ih =>
    obtain ⟨x,a⟩ := p
    rw [bars, List.map_cons]
    change clean (side true (bar (x,a) :: bars d)) = _ ∧
      side false (bar (x,a) :: bars d) = _ ∧
      (side true (bar (x,a) :: bars d)).count none = _
    cases x <;> cases a <;> simp [bar, ih] <;> omega

theorem bars_more (d : Tape) : (side true d).length ≤ (side true (bars d)).length := by
  have h := clean_length (side true (bars d))
  rw [(bars_counts d).1, (bars_counts d).2.2] at h
  have := clean_length (side true d)
  omega

theorem split_side {u v : Marks} (h : side x d = u ++ a :: v) :
    ∃ l r, d = l ++ (x,a) :: r ∧ side x l = u ∧ side x r = v := by
  unfold side at h
  obtain ⟨l, t, rfl, hl, ht⟩ := List.filterMap_eq_append_iff.mp h
  obtain ⟨p, ⟨y,b⟩, r, rfl, hp, hb, hr⟩ := List.filterMap_eq_cons_iff.mp ht
  by_cases eq : y = x
  · subst y
    simp at hb
    subst b
    refine ⟨l ++ p, r, by simp, ?_, hr⟩
    rw [side_append]
    have nil : side x p = [] := List.filterMap_eq_nil_iff.mpr hp
    rw [nil, List.append_nil]
    exact hl
  · simp [eq] at hb

theorem split_bar {p : Bool × Mark} (h : bars d = l ++ p :: r) :
    ∃ l' q r', d = l' ++ q :: r' ∧ bars l' = l ∧ bar q = p ∧ bars r' = r := by
  obtain ⟨l', t, eq, hl, ht⟩ := List.map_eq_append_iff.mp h
  cases t with
  | nil => simp at ht
  | cons q r' => exact ⟨l', q, r', eq, hl, List.cons.inj ht⟩

theorem Reads.gaps (h : Reads z d) (ok : Legal d) : Gaps (side true (bars d)) := by
  intro u t s v eq
  obtain ⟨l, r, e, _, hr⟩ := split_side eq
  obtain ⟨m, n, e', hm, _⟩ := split_side hr
  subst r
  obtain ⟨l', ⟨x,a⟩, r', q, _, head, tail⟩ := split_bar e
  obtain ⟨m', ⟨y,b⟩, n', q', hm', next, _⟩ := split_bar tail
  have root : x = true ∧ a = some v := by
    cases a
    · simp [bar] at head
    · simpa [bar] using head
  have free : b = none := by cases b <;> simp [bar] at next ⊢
  obtain ⟨rfl, rfl⟩ := root
  subst b r' d
  rw [← hm, ← hm']
  apply le_trans _ (bars_more m')
  cases y
  · exact le_of_not_gt fun bad => ok l' m' n' _ _ rfl ⟨bad, trivial⟩
  · apply open_gap (w := z.first) (m₁ := side true l') (m₃ := side true n')
    simp [h.op]

theorem last_free {l : Marks} (mem : none ∈ l) :
    ∃ p q, l = p ++ none :: q ∧ none ∉ q := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : none ∈ l
    · obtain ⟨p,q,e,f⟩ := ih h
      exact ⟨a::p, q, by simp [e], f⟩
    · have e : a = none := by symm; simpa [h] using mem
      subst a
      exact ⟨[], l, rfl, h⟩

theorem after_free {l m r : Marks} (h : marks false w = l ++ (m ++ some v :: r))
    (mem : none ∈ m) : v.count false ≤ (clean m).length := by
  obtain ⟨p,q,rfl,f⟩ := last_free mem
  have a : v.count false ≤ q.length :=
    close_gap (w := w) (m₁ := l ++ p) (m₃ := r) (by simp [h])
  simp only [clean_append, clean_none, clean_id f, List.length_append]
  omega

theorem Reads.legal_bars (h : Reads z d) (ok : Legal d) : Legal (bars d) := by
  intro l m r a b eq bad
  obtain ⟨l', ⟨x,c⟩, t, q, _, head, tail⟩ := split_bar eq
  obtain ⟨m', ⟨y,f⟩, r', q', hm, next, _⟩ := split_bar tail
  obtain ⟨v, rfl, rfl, rfl⟩ : ∃ v, y = false ∧ f = some v ∧ b = some v := by
    cases f with
    | none => simp [bar] at next
    | some v =>
      simp [bar] at next
      exact ⟨v, next.1, rfl, next.2.symm⟩
  subst t d m
  obtain ⟨ba, bb⟩ := bad
  rw [(bars_counts m').2.1] at bb
  change (clean (side false m')).length < v.count false at bb
  cases x with
  | false =>
    have e : c = none := by cases c <;> simp [bar] at head ⊢
    subst c
    apply (Nat.not_le_of_gt bb)
    exact after_free (w := z.second) (l := side false l') (m := none :: side false m')
      (r := side false r') (by simp [h.cl]) (by simp)
  | true =>
    have e : c = a := by cases c <;> simpa [bar] using head
    subst c
    by_cases mem : none ∈ side false m'
    · exact (Nat.not_le_of_gt bb) (after_free (w := z.second) (l := side false l')
        (r := side false r') (by simp [h.cl]) mem)
    rw [clean_id mem] at bb
    apply ok l' m' r' _ _ rfl
    refine ⟨?_, bb⟩
    cases a with
    | none => trivial
    | some u => exact lt_of_le_of_lt (bars_more m') ba

end Growth1324.Forest.Cuts
