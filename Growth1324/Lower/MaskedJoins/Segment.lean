module

public import Growth1324.Lower.MaskedJoins.Price

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open Growth1324.Forest.Trace TreeGaps BlockRenewal

def Accept (A H G : Forest) (B : ℕ → Prop) (prev : Bool) (s : Bits) :=
  Local (A ++ H) G A.length prev s ∧ Simple (ends (ready A H) B) s

def Continue (A H G : Forest) (B : ℕ → Prop) (prev : Bool) (s : Bits) :=
  Local (A ++ H) G A.length prev s ∧ Residual (ends (ready A H) B) s

theorem pieces_spec (A H : Forest) (i : ℕ) :
    (A ++ H).drop i = A.drop i ++ H.drop (i-A.length) ∧
    ∀ n, ready A H (size ((A ++ H).take i) + n) ↔
      ready (A.drop i) (H.drop (i-A.length)) n := by
  by_cases le : i ≤ A.length
  · rw [List.drop_append_of_le_length le, List.take_append_of_le_length le,
      Nat.sub_eq_zero_of_le le, List.drop_zero]
    refine ⟨rfl, fun n => ?_⟩
    have eq := unfinished (A.take i) (A.drop i) H n
    rwa [List.take_append_drop] at eq
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge le)
    rw [List.take_length_add_append, List.drop_length_add_append, Nat.add_sub_cancel_left,
      List.drop_of_length_le (by omega : A.length ≤ A.length+j)]
    refine ⟨rfl, fun n => ?_⟩
    have eq := finished A (H.take j) (H.drop j) n
    rwa [List.take_append_drop] at eq

/-- The chosen X split and C choice, including the empty mask for
an initial singleton consuming no X. -/
abbrev Segment (A H : Forest) :=
  Σ i : Fin ((A ++ H).length+1), MaskedJoins.Choices ((A ++ H).take i.val)
    (quota ((A ++ H).take i.val) A.length)

namespace Segment
variable {A H G D : Forest} {B B' : ℕ → Prop} {prev : Bool} {v s : Bits}

def front (d : Segment A H) := (A ++ H).take d.1.val
def active (d : Segment A H) := A.drop d.1.val
def tail (d : Segment A H) := H.drop (d.1.val-A.length)
def mask (d : Segment A H) := d.2.1.val
def child (d : Segment A H) := d.2.2.val
def letters (d : Segment A H) := spell d.mask ++ [false]

theorem spec (d : Segment A H) :
    A ++ H = d.front ++ (d.active ++ d.tail) ∧
    d.front.length = d.1.val ∧
    Eligible d.front (quota d.front A.length) d.mask d.child ∧
    (∀ n, ready A H (size d.front + n) ↔ ready d.active d.tail n) := by
  have h := pieces_spec A H d.1.val
  refine ⟨?_, ?_, d.2.2.property, h.2⟩
  · unfold front active tail
    rw [← h.1, List.take_append_drop]
  · exact (List.length_take ..).trans (Nat.min_eq_left (Nat.le_of_lt_succ d.1.isLt))

theorem join (d : Segment A H) : Join d.front [node d.child] d.letters :=
  join_wrap (join_iff.mpr (eligible_iff.mp d.spec.2.2.1).2.1)

theorem start (d : Segment A H) : d.letters[0]? = some false :=
  (spell_start d.mask []).mpr ((required_quota d.spec.2.2.1.1).mp d.spec.2.2.1.2.2.1).1

theorem price (d : Segment A H) {h : ℝ} (hh : h ≠ 0) (G : Forest) (v : Bits) :
    charge h A H (node d.child :: G) (d.letters ++ v) =
      offset h A * charge h d.active d.tail G v :=
  price_y hh d.join d.start ⟨_,rfl⟩ d.spec.2.2.2

theorem residual (d : Segment A H)
    (sub : ∀ n, B n → Boundary (node d.child :: G) n)
    (sh : ∀ n, B (half (node d.child)+n) ↔ B' n) :
    Simple (ends (ready A H) B) (d.letters ++ v) ↔
      Residual (ends (ready d.active d.tail) B') v := by
  have num := d.join.2
  rw [size_cons, show size [] = 0 from rfl, add_zero] at num
  exact simple_shift (by simp [letters]) (y_clear d.start ⟨_,rfl⟩ num sub)
    (y_shift d.join d.spec.2.2.2 sh)

theorem assemble (d : Segment A H)
    (sub : ∀ n, B n → Boundary (node d.child :: G) n)
    (sh : ∀ n, B (half (node d.child)+n) ↔ B' n)
    (r : Continue d.active d.tail G B' true v) (prev : Bool) :
    (d.letters ++ v)[0]? = some false ∧
      Accept A H (node d.child :: G) B prev (d.letters ++ v) := by
  have eq : A.length - d.front.length = d.active.length := by
    rw [d.spec.2.1, active, List.length_drop]
  let p : Part (A ++ H) d.child G A.length (d.letters ++ v) :=
    ⟨d.front, d.active ++ d.tail, d.mask, v, d.spec.1, by simp [letters],
      d.spec.2.2.1, by rw [eq]; exact r.1⟩
  have f := p.reassemble prev
  exact ⟨f.1, f.2, (d.residual sub sh).mpr r.2⟩

theorem decompose (sub : ∀ n, B n → Boundary (node D :: G) n)
    (sh : ∀ n, B (half (node D)+n) ↔ B' n) (st : s[0]? = some false)
    (h : Accept A H (node D :: G) B prev s) :
    ∃ (d : Segment A H) (v : Bits), d.child = D ∧ d.letters ++ v = s ∧
      Continue d.active d.tail G B' true v := by
  obtain ⟨p⟩ := partition st h.1
  let i : Fin ((A ++ H).length+1) :=
    ⟨p.front.length, by
      have len := congrArg List.length p.split
      conv at len => rhs; rw [List.length_append]
      omega⟩
  have f : (A ++ H).take i.val = p.front := by
    change (A ++ H).take p.front.length = _
    exact (congrArg (List.take p.front.length) p.split).trans List.take_left
  have c : Eligible ((A ++ H).take i.val) (quota ((A ++ H).take i.val) A.length) p.mask D := by
    rw [f]; exact p.choice
  let d : Segment A H := ⟨i, ⟨⟨p.mask,c.1⟩, ⟨D,c⟩⟩⟩
  have w : d.letters ++ p.rest = s := by
    change (spell p.mask ++ [false]) ++ p.rest = s
    simpa only [List.append_assoc, List.singleton_append] using p.word.symm
  refine ⟨d, p.rest, rfl, w, ?_, (d.residual sub sh).mp (w.symm ▸ h.2)⟩
  have e : d.active ++ d.tail = p.back :=
    List.append_cancel_left (show p.front ++ (d.active ++ d.tail) = p.front ++ p.back by
      have t := d.spec.1
      rw [show d.front = p.front from f] at t
      exact t.symm.trans p.split)
  rw [e, active, List.length_drop]
  exact p.tail

theorem unique {d r : Segment A H} (a : d.child = r.child)
    (b : d.letters ++ v = r.letters ++ s) : d = r ∧ v = s := by
  have y (p : Segment A H) : (spell p.mask).count false = size p.child :=
    (spell_counts p.mask).2.trans p.spec.2.2.1.2.1
  simp only [letters, List.append_assoc, List.singleton_append] at b
  have len := occ_unique
    (show Occ (spell d.mask ++ false :: v) false (size d.child) (spell d.mask).length from
      ⟨_,_,rfl,y d,rfl⟩)
    ⟨spell r.mask,s,b,(y r).trans (congrArg size a.symm),rfl⟩
  have eq := congrArg (List.take (spell d.mask).length) b
  rw [List.take_left, len, List.take_left] at eq
  rw [eq] at b
  refine ⟨?_, (List.cons.inj (List.append_cancel_left b)).2⟩
  have sizeEq : size d.front = size r.front := d.spec.2.2.1.1.symm.trans
    ((congrArg List.length (spell_injective eq)).trans r.spec.2.2.1.1)
  have fe := (split_eq (d.spec.1.symm.trans r.spec.1) sizeEq).1
  have idx : d.1 = r.1 := Fin.ext (d.spec.2.1.symm.trans
    ((congrArg List.length fe).trans r.spec.2.1))
  obtain ⟨i,x⟩ := d
  obtain ⟨j,y'⟩ := r
  change i = j at idx
  subst j
  exact congrArg (Sigma.mk i) (emit_injective (show emit x = emit y' from Prod.ext a eq))

end Segment
end Growth1324.Lower.MaskedJoins
