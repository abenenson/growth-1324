module

public import Growth1324.Lower.BlockRenewal.Sums

@[expose] public section

/-! A rank choice in a tree is a composition of its size. Each entry
stores the number of omitted ranks. The retained rank is first in an X
run and last in a Y run. Boundaries can group runs by tree or by block. -/
namespace Growth1324.Lower.BlockRenewal
open Growth1324.Forest.Trace TreeGaps

abbrev Runs := List (Bool × ℕ)
def bits (d : Runs) : Bits := d.map Prod.fst
def side (b : Bool) (d : Runs) := d.filterMap (fun r => if r.1 = b then some r.2 else none)
def expand (d : Runs) : Bits := d.flatMap fun r => List.replicate (r.2 + 1) r.1
def width (l : List ℕ) := (l.map Nat.succ).sum

variable {d e : Runs} {u v : Bits} {x y : List ℕ} {b : Bool}

theorem side_append (b : Bool) (d e : Runs) :
    side b (d ++ e) = side b d ++ side b e := by simp [side]

theorem bits_append (d e : Runs) : bits (d ++ e) = bits d ++ bits e := by simp [bits]

theorem expand_append (d e : Runs) : expand (d ++ e) = expand d ++ expand e := by
  simp [expand]

theorem width_append (x y : List ℕ) : width (x ++ y) = width x + width y := by
  simp [width]

theorem width_pos (h : x ≠ []) : 0 < width x := by
  cases x <;> simp_all [width]

theorem bits_count (d : Runs) (b : Bool) : (bits d).count b = (side b d).length := by
  induction d with
  | nil => rfl
  | cons r d ih =>
    unfold bits side at *
    by_cases h : r.1 = b <;> simp [h, ih]

theorem expand_count (d : Runs) (b : Bool) : (expand d).count b = width (side b d) := by
  induction d with
  | nil => rfl
  | cons r d ih =>
    unfold expand side width at *
    by_cases h : r.1 = b <;> simp [List.count_replicate, h, Ne.symm, ih]

theorem interleave (s : Bits) (x y : List ℕ) (hx : s.count true = x.length)
    (hy : s.count false = y.length) :
    ∃ d, bits d = s ∧ side true d = x ∧ side false d = y := by
  induction s generalizing x y with
  | nil =>
    simp only [List.count_nil, eq_comm (a := 0), List.length_eq_zero_iff] at hx hy
    exact ⟨[], rfl, hx.symm, hy.symm⟩
  | cons b s ih =>
    cases b with
    | false =>
      cases y with
      | nil => simp at hy
      | cons n y =>
        obtain ⟨d, rfl, rfl, rfl⟩ := ih x y (by simpa using hx) (by simpa using hy)
        exact ⟨(false,n) :: d, rfl, rfl, rfl⟩
    | true =>
      cases x with
      | nil => simp at hx
      | cons n x =>
        obtain ⟨d, rfl, rfl, rfl⟩ := ih x y (by simpa using hx) (by simpa using hy)
        exact ⟨(true,n) :: d, rfl, rfl, rfl⟩

theorem interleave_unique (h : bits d = bits e)
    (a : side true d = side true e) (c : side false d = side false e) : d = e := by
  induction d generalizing e with
  | nil => simpa [bits] using h.symm
  | cons r d ih =>
    cases e with
    | nil => simp [bits] at h
    | cons t e =>
      obtain ⟨b,n⟩ := r
      obtain ⟨b',m⟩ := t
      obtain ⟨rfl, eq⟩ := List.cons.inj h
      cases b <;> simp [side] at a c
      · rw [c.1, ih eq a c.2]
      · rw [a.1, ih eq a.2 c]

variable {A : Type} {l k z : List A}

theorem compare_prefix (h : l <+: z) (g : k <+: z) : l <+: k ∨ k <+: l := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨c, eq⟩ := g
  rcases List.append_eq_append_iff.mp eq with ⟨s, e, _⟩ | ⟨s, e, _⟩
  · exact Or.inr ⟨s, e.symm⟩
  · exact Or.inl ⟨s, e.symm⟩

theorem prefix_length_eq (h : l <+: z) (g : k <+: z) (eq : l.length = k.length) :
    l = k := by
  exact (List.prefix_iff_eq_take.mp h).trans (by rw [eq, ← List.prefix_iff_eq_take.mp g])

theorem width_strict (h : x <+: y) (ne : x ≠ y) : width x < width y := by
  obtain ⟨a, rfl⟩ := h
  have p := width_pos (x := a) (by rintro rfl; simp at ne)
  rw [width_append]
  omega

theorem prefix_width_eq {z : List ℕ} (h : x <+: z) (g : y <+: z)
    (eq : width x = width y) : x = y := by
  by_contra ne
  rcases compare_prefix h g with e | e
  · exact (width_strict e ne).ne eq
  · exact (width_strict e (Ne.symm ne)).ne eq.symm

theorem width_inside {z : List ℕ} {n : ℕ} (h : x ++ [n] <+: z) (g : y <+: z) :
    ¬ (width x < width y ∧ width y < width x + (n+1)) := by
  rintro ⟨a,c⟩
  have len : x.length < y.length := by
    rcases compare_prefix ((List.prefix_append x [n]).trans h) g with e | e
    · obtain ⟨t, rfl⟩ := e
      cases t <;> simp_all
    · exact (a.not_ge (by obtain ⟨t, rfl⟩ := e; rw [width_append]; omega)).elim
  rcases compare_prefix h g with e | e
  · obtain ⟨t, rfl⟩ := e
    simp [width] at c
    omega
  · have eq := prefix_length_eq h g (by
      have := e.length_le
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      omega)
    rw [← eq, width_append] at c
    simp [width] at c

def AtEnd (f : A → ℕ) (l : List A) (i : ℕ) : Prop :=
  ∃ a, a <+: l ∧ i = (a.map f).sum

abbrev Groups := List (List ℕ)
def small (g : Groups) := AtEnd List.length g
def large (g : Groups) := AtEnd width g

theorem prefix_flat {p g : Groups} (h : p <+: g) : p.flatten <+: g.flatten := by
  obtain ⟨t, rfl⟩ := h
  rw [List.flatten_append]
  exact List.prefix_append _ _

theorem flat_width (g : Groups) : width g.flatten = (g.map width).sum := by
  induction g with
  | nil => rfl
  | cons a g ih => simp only [List.flatten_cons, width_append, ih, List.map_cons, List.sum_cons]

theorem end_iff {g : Groups} (h : x <+: g.flatten) :
    small g x.length ↔ large g (width x) := by
  constructor
  · rintro ⟨p, hp, e⟩
    have eq := prefix_length_eq h (prefix_flat hp) (by simpa only [List.length_flatten] using e)
    exact ⟨p, hp, eq ▸ flat_width p⟩
  · rintro ⟨p, hp, e⟩
    have eq := prefix_width_eq h (prefix_flat hp) (e.trans (flat_width p).symm)
    exact ⟨p, hp, eq ▸ List.length_flatten⟩

theorem no_inside {g : Groups} {i n : ℕ} (h : x ++ [n] <+: g.flatten)
    (a : width x < i) (c : i < width x + (n+1)) : ¬ large g i := by
  rintro ⟨p, hp, rfl⟩
  apply width_inside h (prefix_flat hp)
  rw [flat_width]
  exact ⟨a,c⟩

end Growth1324.Lower.BlockRenewal
