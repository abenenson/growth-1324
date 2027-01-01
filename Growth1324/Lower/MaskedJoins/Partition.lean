module

public import Growth1324.Lower.MaskedJoins.Choices

@[expose] public section

/-! Local partition at the first root close. The quota refers only to
active trees. A preceding close can pay for the first required open. -/
namespace Growth1324.Lower.MaskedJoins
open Growth1324.Forest.Trace TreeGaps
open Growth1324.Forest.Cuts (rank)

def YRequired : Forest → Bits → Prop
  | [], _ => True
  | x :: G, c =>
    c.take (half x - 1) = List.replicate (half x - 1) true ∧
    YRequired G (c.drop (half x))

def Local (F G : Forest) (e : Nat) (prev : Bool) (s : Bits) : Prop :=
  Legal F G s ∧ Required F e (xMask prev s) ∧ YRequired G (yMask s)

def quota (I : Forest) (e : Nat) := min (max 1 e) I.length

variable {F G I H D : Forest} {b c u v s : Bits} {e : Nat} {prev : Bool}

theorem required_split (h : b.length = size I) :
    Required (I ++ H) e (b ++ c) ↔ Required I e b ∧ Required H (e-I.length) c := by
  induction I generalizing b e with
  | nil =>
    have eq : b = [] := List.length_eq_zero_iff.mp h
    simp [eq, Required]
  | cons x I ih =>
    rw [size_cons] at h
    have le : half x ≤ b.length := by omega
    rw [List.cons_append, Required, Required, List.drop_append_of_le_length le,
      ih (by rw [List.length_drop]; omega), List.length_cons,
      show e-1-I.length = e-(I.length+1) by omega, and_assoc]
    apply and_congr_left'
    exact forall_congr' fun k => forall_congr' fun hk => by
      rw [List.getElem?_append_left (hk.trans_le le)]

theorem required_min :
    Required I (min e I.length) b ↔ Required I e b := by
  induction I generalizing e b with
  | nil => simp [Required]
  | cons x I ih =>
    rw [Required, Required, List.length_cons,
      show min e (I.length+1) - 1 = min (e-1) I.length by omega, ih]
    simp

theorem required_quota (len : b.length = size I) :
    Required I (quota I e) b ↔ (b = [] ∨ b[0]? = some true) ∧ Required I e b := by
  rw [quota, required_min]
  cases I with
  | nil =>
    have eq : b = [] := List.length_eq_zero_iff.mp len
    simp [eq, Required]
  | cons x I =>
    rw [size_cons] at len
    have pos := (tree_counts x).2.2
    have ne : b ≠ [] := by intro h; rw [h, List.length_nil] at len; omega
    rw [Required, Required, show max 1 e - 1 = e - 1 by omega]
    constructor
    · rintro ⟨h, r⟩
      exact ⟨.inr (h 0 pos (.inr (by omega))), fun k hk _ => h k hk (.inr (by omega)), r⟩
    · rintro ⟨first, h, r⟩
      refine ⟨fun k hk _ => ?_, r⟩
      cases k with
      | zero => exact first.resolve_left ne
      | succ k => exact h _ hk (.inl (by omega))

theorem y_length (s : Bits) : (yMask s).length = s.count false := by
  induction s with
  | nil => rfl
  | cons x s ih => cases x <;> simp [yMask, ih]

theorem y_required_split (h : u.count false = size D) :
    YRequired (node D :: G) (yMask (u ++ false :: v)) ↔
      yMask u = List.replicate (u.count false) true ∧ YRequired G (yMask v) := by
  rw [YRequired, half_node, Nat.add_sub_cancel, y_split, ← h, ← y_length,
    List.take_left, List.drop_length_add_append, List.drop_succ_cons, List.drop_zero]

theorem x_start (h : s[0]? = some false) (prev : Bool) : xMask prev s = xMask false s := by
  cases s with
  | nil => contradiction
  | cons x s => cases x <;> first | rfl | simp at h

/-- I and H are the active prefix and suffix. The prefix is allowed to
be empty. The terminal close belongs to neither spell b nor v. -/
structure Part (F D G : Forest) (e : Nat) (s : Bits) where
  front : Forest
  back : Forest
  mask : Bits
  rest : Bits
  split : F = front ++ back
  word : s = spell mask ++ false :: rest
  choice : Eligible front (quota front e) mask D
  tail : Local back G (e-front.length) true rest

theorem local_split (j : Join I D (spell b)) (k : Join H G v) :
    ((spell b ++ false :: v)[0]? = some false ∧
      Local (I ++ H) (node D :: G) e prev (spell b ++ false :: v)) ↔
    Eligible I (quota I e) b D ∧ Local H G (e-I.length) true v := by
  have len := (spell_counts b).1.symm.trans j.1
  have le : Legal (I ++ H) (node D :: G) (spell b ++ false :: v) ↔
      Legal I D (spell b) ∧ Legal H G v := by
    simpa only [List.singleton_append, List.append_assoc, legal_wrap j] using
      (legal_append_iff (join_wrap j) k)
  have yy : YRequired (node D :: G) (yMask (spell b ++ false :: v)) ↔
      YRequired G (yMask v) := by
    rw [y_required_split j.2, (spell_counts b).2]
    have y := y_spell b []
    simp [yMask] at y
    simp [y]
  unfold Local
  rw [le, yy, eligible_iff, required_quota len]
  by_cases st : (spell b ++ false :: v)[0]? = some false
  · rw [x_start st prev, x_spell, xMask, required_split len, ← spell_start b v]
    tauto
  · rw [← spell_start b v]
    tauto

theorem partition (start : s[0]? = some false) (h : Local F (node D :: G) e prev s) :
    Nonempty (Part F D G e s) := by
  have j := join_iff.mpr h.1.1
  have enough : size D < s.count false := by
    rw [j.2, size_cons, half_node]
    omega
  obtain ⟨t, yt⟩ := occ_exists enough
  obtain ⟨I, H, rfl, bound⟩ := first_boundary h.1 start yt
  obtain ⟨u, v, rfl, y, rfl⟩ := yt
  rw [rank, List.take_left] at bound
  have r := (y_required_split y).mp h.2.2
  obtain ⟨b, rfl⟩ := spell_of_y r.1
  have k : Join H G v := by
    obtain ⟨x, z⟩ := j
    rw [size_append, List.count_append, List.count_cons, bound] at x
    rw [size_cons, half_node, List.count_append, List.count_cons, y] at z
    simp at x z
    exact ⟨by omega, by omega⟩
  obtain ⟨p, q⟩ := (local_split (show Join I D (spell b) from ⟨bound, y⟩) k).mp ⟨start, h⟩
  exact ⟨⟨I, H, b, v, rfl, rfl, p, q⟩⟩

theorem Part.reassemble (p : Part F D G e s) (prev : Bool) :
    s[0]? = some false ∧ Local F (node D :: G) e prev s := by
  obtain ⟨I, H, b, v, rfl, rfl, c, r⟩ := p
  exact (local_split (join_iff.mpr (eligible_iff.mp c).2.1) (join_iff.mpr r.1.1)).mpr ⟨c, r⟩

theorem Part.empty_iff (p : Part F D G e s) :
    p.front = [] ↔ D = [] := by
  have len := p.choice.1
  have num := p.choice.2.1
  constructor
  · intro h
    rw [h] at len
    rw [List.length_eq_zero_iff.mp len] at num
    exact size_zero num.symm
  · intro h
    by_contra ne
    have pos : 0 < quota p.front e := by
      have := List.length_pos_of_ne_nil ne
      unfold quota
      omega
    have first := required_first p.choice.2.2.1 ne pos
    have zero : p.mask.count true = 0 := num.trans (congrArg size h)
    exact List.count_eq_zero.mp zero (List.mem_of_getElem? first)

theorem part_unique (p r : Part F D G e s) : p = r := by
  obtain ⟨I, H, b, v, rfl, rfl, c, _⟩ := p
  obtain ⟨J, K, d, w, split, word, f, _⟩ := r
  have a := join_iff.mpr (eligible_iff.mp c).2.1
  have g := join_iff.mpr (eligible_iff.mp f).2.1
  have t := occ_unique (show Occ (spell b ++ false :: v) false (size D) (spell b).length from
    ⟨_, _, rfl, a.2, rfl⟩) ⟨spell d, w, word, g.2, rfl⟩
  have eq := congrArg (List.take (spell b).length) word
  rw [List.take_left, t, List.take_left] at eq
  obtain rfl := spell_injective eq
  obtain rfl := (List.cons.inj (List.append_cancel_left word)).2
  obtain ⟨rfl, rfl⟩ := split_eq split (a.1.symm.trans g.1)
  rfl

end Growth1324.Lower.MaskedJoins
