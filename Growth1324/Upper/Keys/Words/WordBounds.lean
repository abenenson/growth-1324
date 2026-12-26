module
prelude
public import Growth1324.Upper.Keys.Words.LocalCertificates

@[expose] public section
namespace Graph
open Forest

abbrev Word := List Bool
-- false is '(' and true is ')', in lexicographic order.
def opens : Word → Nat
  | [] => 0
  | false :: w => opens w + 1
  | true :: w => opens w

/-- Minimum initial depth that prevents any close from underflowing. -/
def need : Word → Nat
  | [] => 0
  | false :: w => need w - 1
  | true :: w => need w + 1

def vertices : Forest → Nat
  | z => 0
  | n x y => vertices x + vertices y + 1

def spell : Forest → Word
  | z => []
  | n x y => false :: (spell x ++ true :: spell y)

def joinF : Forest → Forest → Forest
  | z, g => g
  | n x y, g => n x (joinF y g)

def crossing (p : Forest) := joinF p (n z z)

structure Parsed where
  front : Forest
  pending : List Forest
  rest : Option Word

/-- Right-to-left matching. At an unmatched open keep the entire suffix.
The leftmost such open overwrites all younger ones. -/
def parse : Word → Parsed
  | [] => ⟨z, [], none⟩
  | true :: w =>
    let a := parse w
    ⟨z, a.front :: a.pending, a.rest⟩
  | false :: w =>
    let a := parse w
    match a.pending with
    | [] => ⟨z, [], some w⟩
    | f :: fs => ⟨n a.front f, fs, a.rest⟩

def unwind : List Forest → Option Word → Word
  | [], none => []
  | [], some u => false :: u
  | f::fs, u => true :: (spell f ++ unwind fs u)

def LastOpen (w : Word) := w.getLast? = some false
def Legal (u : Word) := need u = 0 ∧ (u = [] ∨ LastOpen u) ∧ opens u < 10
def Short (w : Word) := need w = 0 ∧ w.length = 2 * opens w ∧ opens w < 10
def Long (w : Word) := need w = 0 ∧ LastOpen w ∧ opens w = 10

theorem sizes (f : Forest) (w : Word) :
    opens (spell f ++ w) = vertices f + opens w ∧
    (spell f ++ w).length = 2 * vertices f + w.length ∧
    need (spell f ++ w) = need w := by
  induction f generalizing w with
  | z => simp [spell, vertices]
  | n x y ix iy =>
    obtain ⟨a,b,c⟩ := ix (true :: (spell y ++ w))
    obtain ⟨d,e,f⟩ := iy w
    simp only [spell, List.cons_append, List.append_assoc, opens, need, List.length_cons,
      vertices] at a b c ⊢
    omega

theorem word_bound (w : Word) : w.length ≤ 2 * opens w + need w := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons b w ih => cases b <;> simp only [opens, need, List.length_cons] <;> omega

theorem last_spell (f : Forest) : LastOpen (spell f) → False := by
  induction f with
  | z => simp [LastOpen, spell]
  | n x y _ iy =>
    unfold LastOpen at *
    simp only [spell, List.getLast?_cons, List.getLast?_append]
    cases h : (spell y).getLast? with
    | none => simp
    | some b => cases b <;> simp_all

theorem cross_size (p : Forest) : vertices (crossing p) = vertices p + 1 := by
  induction p with
  | z => rfl
  | n x y _ ih =>
    change vertices x + vertices (crossing y) + 1 = vertices x + vertices y + 1 + 1
    omega

theorem cross_inj {p q : Forest} (h : crossing p = crossing q) : p = q := by
  have nz (f : Forest) : crossing f ≠ z := by cases f <;> simp [crossing, joinF]
  induction p generalizing q with
  | z =>
    cases q with
    | z => rfl
    | n a b => exact False.elim (nz b (Forest.n.inj h).2.symm)
  | n x y _ ih =>
    cases q with
    | z => exact False.elim (nz y (Forest.n.inj h).2)
    | n a b =>
      obtain ⟨rfl,e⟩ := Forest.n.inj h
      rw [ih e]

theorem join_zero (f : Forest) : joinF f z = f := by
  induction f with
  | z => rfl
  | n x y _ ih => simp only [joinF, ih]

theorem parse_spell (f : Forest) (w : Word) :
    parse (spell f ++ w) =
      ⟨joinF f (parse w).front, (parse w).pending, (parse w).rest⟩ := by
  induction f generalizing w with
  | z => rfl
  | n x y ix iy =>
    simp only [spell, List.cons_append, List.append_assoc, parse, ix, iy, joinF, join_zero]

theorem parse_spec (w : Word) :
    (parse w).pending.length = need w ∧
    spell (parse w).front ++ unwind (parse w).pending (parse w).rest = w ∧
    ∀ u, (parse w).rest = some u → need u = 0 := by
  induction w with
  | nil => exact ⟨rfl,rfl,fun _ h => by contradiction⟩
  | cons b w ih =>
    cases h : parse w with
    | mk x fs u =>
      rw [h] at ih
      obtain ⟨a,bw,c⟩ := ih
      cases b with
      | true =>
        simp only [parse, h, spell, unwind, List.nil_append, need, List.length_cons]
        exact ⟨congrArg Nat.succ a, congrArg (List.cons true) bw, c⟩
      | false =>
        cases fs with
        | nil =>
          change 0 = need w at a
          simp [parse, h, need, ← a, spell, unwind]
        | cons y ys =>
          change ys.length + 1 = need w at a
          simp only [parse, h, need, ← a, Nat.add_sub_cancel, spell, List.cons_append,
            List.append_assoc]
          simp only [unwind] at bw
          exact ⟨trivial, congrArg (List.cons false) bw, c⟩

theorem short_form {w : Word} (h : Short w) :
    ∃ f, spell f = w ∧ vertices f < 10 ∧ parse w = ⟨f, [], none⟩ := by
  obtain ⟨hn,hl,ho⟩ := h
  obtain ⟨a,b,c⟩ := parse_spec w
  cases e : parse w with
  | mk f fs t =>
    rw [e] at a b c
    have emp : fs = [] := List.eq_nil_of_length_eq_zero (a.trans hn)
    subst fs
    cases t with
    | none =>
      change spell f ++ [] = w at b
      obtain ⟨x,_,_⟩ := sizes f []
      rw [b] at x
      exact ⟨f, by simpa using b, by simpa [x, opens] using ho, rfl⟩
    | some u =>
      change spell f ++ false :: u = w at b
      obtain ⟨x,y,_⟩ := sizes f (false :: u)
      rw [b, opens] at x
      rw [b, List.length_cons] at y
      have le := word_bound u
      have hu := c u rfl
      omega

theorem long_form {w : Word} (h : Long w) :
    ∃ p u, spell p ++ false :: u = w ∧ Legal u ∧ vertices p + 1 + opens u = 10 ∧
      parse w = ⟨p, [], some u⟩ := by
  obtain ⟨hn,hl,ho⟩ := h
  obtain ⟨a,b,c⟩ := parse_spec w
  cases e : parse w with
  | mk f fs t =>
    rw [e] at a b c
    have emp : fs = [] := List.eq_nil_of_length_eq_zero (a.trans hn)
    subst fs
    cases t with
    | none =>
      change spell f ++ [] = w at b
      rw [List.append_nil] at b
      exact False.elim (last_spell f (b.symm ▸ hl))
    | some u =>
      change spell f ++ false :: u = w at b
      obtain ⟨x,_,_⟩ := sizes f (false :: u)
      rw [b, opens] at x
      refine ⟨f,u,b,⟨c u rfl,?_,by omega⟩,by omega,rfl⟩
      rw [← b] at hl
      cases u with
      | nil => exact .inl rfl
      | cons y ys =>
        right
        simpa [LastOpen, List.getLast?_cons] using hl
/-- A forest with fewer than ten vertices spells a short word that parses back to the forest with nothing pending. -/
theorem short_spell {f : Forest} (h : vertices f < 10) :
    Short (spell f) ∧ parse (spell f) = ⟨f, [], none⟩ := by
  obtain ⟨a,b,c⟩ := sizes f []
  have e := parse_spell f []
  simp only [List.append_nil, opens, need, List.length_nil, Nat.add_zero, parse, join_zero] at a b c e
  exact ⟨⟨c,by rw [a,b],a.symm ▸ h⟩,e⟩

theorem long_spell {p : Forest} {u : Word} (hu : Legal u)
    (he : vertices p + 1 + opens u = 10) :
    Long (spell p ++ false :: u) ∧ parse (spell p ++ false :: u) = ⟨p, [], some u⟩ := by
  obtain ⟨hn,hl,_⟩ := hu
  obtain ⟨x,_,y⟩ := sizes p (false :: u)
  rw [opens] at x
  rw [need, hn] at y
  refine ⟨⟨y,?_,by omega⟩,?_⟩
  · rcases hl with rfl | hl
    · simp [LastOpen]
    · unfold LastOpen at *
      simp [List.getLast?_cons, hl]
  · have e := List.eq_nil_of_length_eq_zero ((parse_spec u).1.trans hn)
    rw [parse_spell]
    simp [parse, e, join_zero]

end Graph
