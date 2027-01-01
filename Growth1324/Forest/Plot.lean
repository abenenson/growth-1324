module

public import Growth1324.Statement
public import Growth1324.Forest.Trace
public import Growth1324.Forest.Plot.Edges

@[expose] public section

/-!
# Finite traces and ordinary avoiding permutations

Use `complete_iff` for the literal cell and join tests. For any profile,
`fixedInjection` draws its complete projections and `fixed_card_le` counts
them. In the other direction `encoding` uses positive longest slices.
Only the profile and finite edge words are data. The equations
`fixed_dots`, `encode_spec` and `decode_encode` describe recovery.
-/

namespace Growth1324.Forest.Plot

abbrev Avoider (n : ℕ) := {π : Equiv.Perm (Fin n) // Growth1324.Avoids π}
abbrev Fixed (p : List ℕ) := {t : Projection p // Complete p t}

def dots {n : ℕ} (π : Equiv.Perm (Fin n)) : Graph := fun x y =>
  ∃ i : Fin n, x = i.val ∧ y = (π i).rev.val

variable {n : ℕ} {p : List ℕ} {g : Graph} {π σ : Equiv.Perm (Fin n)}

theorem dots_square (π : Equiv.Perm (Fin n)) : Square n (dots π) := by
  constructor
  · rintro _ _ ⟨i, rfl, rfl⟩
    exact ⟨i.isLt, (π i).rev.isLt⟩
  · intro x l
    exact ⟨_, ⟨x,l⟩, rfl, rfl⟩
  · intro y l
    let j : Fin n := ⟨y,l⟩
    exact ⟨_, π.symm j.rev, rfl, by rw [π.apply_symm_apply, Fin.rev_rev]⟩
  · rintro _ _ _ ⟨i, rfl, rfl⟩ ⟨j, e, rfl⟩
    rw [Fin.ext e]
  · rintro _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, e⟩
    rw [π.injective (Fin.rev_inj.mp (Fin.ext e))]

theorem dots_injective (e : dots π = dots σ) : π = σ := by
  ext i
  have p : dots σ i.val (π i).rev.val := e ▸ (show dots π _ _ from ⟨i, rfl, rfl⟩)
  have q : dots σ i.val (σ i).rev.val := ⟨i, rfl, rfl⟩
  exact congrArg Fin.val (Fin.rev_inj.mp (Fin.ext ((dots_square σ).rowEq p q)))

theorem dots_safe : Safe (dots π) ↔ Growth1324.Avoids π := by
  constructor
  · rintro s ⟨i, j, k, l, ij, jk, kl, ik, kj, jl⟩
    exact s ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩ ⟨k, rfl, rfl⟩ ⟨l, rfl, rfl⟩
      ij jk kl (Fin.rev_lt_rev.mpr jl) (Fin.rev_lt_rev.mpr kj) (Fin.rev_lt_rev.mpr ik)
  · rintro a _ _ _ _ _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩ ⟨k, rfl, rfl⟩
      ⟨l, rfl, rfl⟩ ij jk kl lj jk' ki
    exact a ⟨i, j, k, l, ij, jk, kl, Fin.rev_lt_rev.mp ki, Fin.rev_lt_rev.mp jk',
      Fin.rev_lt_rev.mp lj⟩

theorem Square.permutation (s : Square n g) (safe : Safe g) :
    ∃ a : Avoider n, dots a.val = g := by
  have ex (i : Fin n) : ∃ j : Fin n, g i.val j.val := by
    obtain ⟨y, e⟩ := s.row i.isLt
    exact ⟨⟨y,(s.bounds e).2⟩, e⟩
  choose f hf using ex
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      exact Fin.ext (s.colEq (hf i) (e.symm ▸ hf j))
    · intro j
      obtain ⟨x, e⟩ := s.col j.isLt
      exact ⟨⟨x,(s.bounds e).1⟩, Fin.ext (s.rowEq (hf _) e)⟩
  let π := Equiv.ofBijective (fun i => (f i).rev) (Fin.rev_bijective.comp bij)
  have eval (i : Fin n) : (π i).rev = f i := Fin.rev_rev _
  have e : dots π = g := by
    funext x y
    apply propext
    constructor
    · rintro ⟨i, rfl, rfl⟩
      rw [eval]
      exact hf _
    · intro p
      let i : Fin n := ⟨x,(s.bounds p).1⟩
      exact ⟨i, rfl, by rw [eval]; exact s.rowEq p (hf i)⟩
  exact ⟨⟨π, dots_safe.mp (by rwa [e])⟩, e⟩

noncomputable def fixed (sum : p.sum = n) (t : Fixed p) : Avoider n :=
  Classical.choose (Square.permutation (n := n) (sum ▸ t.property.spec.1) t.property.spec.2.1)

theorem fixed_dots (sum : p.sum = n) (t : Fixed p) :
    dots (fixed sum t).val = draw p t.val :=
  Classical.choose_spec (Square.permutation (n := n) (sum ▸ t.property.spec.1) t.property.spec.2.1)

theorem fixed_injective (sum : p.sum = n) : Function.Injective (fixed sum) := by
  intro a b e
  apply Subtype.ext
  apply a.property.injective b.property
  rw [← fixed_dots sum, ← fixed_dots sum b, e]

noncomputable def fixedInjection (sum : p.sum = n) : Fixed p ↪ Avoider n :=
  ⟨fixed sum, fixed_injective sum⟩

theorem fixed_finite (p : List ℕ) : Finite (Fixed p) :=
  Finite.of_injective _ (fixed_injective (p := p) rfl)

theorem fixed_card_le (sum : p.sum = n) : Nat.card (Fixed p) ≤ Growth1324.a n :=
  Nat.card_le_card_of_injective _ (fixed_injective sum)

/-- All positive profiles and their X-initial complete traces. Greediness is
a theorem about the encoder, not a restriction on this type. -/
structure Code (n : ℕ) where
  profile : List ℕ
  projections : Projection profile
  sum : profile.sum = n
  positive : ∀ m ∈ profile, 0 < m
  complete : Complete profile projections
  starts : Starts profile projections

noncomputable def decode (c : Code n) : Avoider n :=
  fixed c.sum ⟨c.projections, c.complete⟩

theorem decode_dots (c : Code n) :
    dots (decode c).val = draw c.profile c.projections :=
  fixed_dots c.sum ⟨c.projections, c.complete⟩

/-- Every length-n avoider has a greedy staircase code whose drawing is its plot. -/
theorem code_exists (a : Avoider n) :
    ∃ c : Code n, Greedy c.profile c.projections ∧
      draw c.profile c.projections = dots a.val := by
  obtain ⟨p, t, s, pos, ok, st, greedy, e⟩ :=
    greedy_exists (dots_square a.val) (dots_safe.mpr a.property)
  exact ⟨⟨p, t, s, pos, ok, st⟩, greedy, e⟩

noncomputable def encode (a : Avoider n) : Code n := Classical.choose (code_exists a)

theorem encode_spec (a : Avoider n) :
    Greedy (encode a).profile (encode a).projections ∧
      draw (encode a).profile (encode a).projections = dots a.val :=
  Classical.choose_spec (code_exists a)

theorem decode_encode (a : Avoider n) : decode (encode a) = a :=
  Subtype.ext (dots_injective ((decode_dots _).trans (encode_spec a).2))

theorem encode_injective (n : ℕ) : Function.Injective (encode (n := n)) :=
  Function.LeftInverse.injective decode_encode

noncomputable def encoding (n : ℕ) : Avoider n ↪ Code n :=
  ⟨encode, encode_injective n⟩

theorem Code.nonempty (c : Code n) (h : 0 < n) : c.profile ≠ [] := by
  intro e
  have := c.sum
  rw [e, List.sum_nil] at this
  omega

theorem Code.first_letter (c : Code n) (i : ℕ) (l : i+1 < c.profile.length) :
    (readEdge c.projections (2*i+1))[0]? = some true := starts_iff.mp c.starts i l

theorem Code.ext_of_draw {a b : Code n} (p : a.profile = b.profile)
    (e : draw a.profile a.projections = draw b.profile b.projections) : a = b := by
  cases a with
  | mk pa ta sa ha ca fa =>
    cases b with
    | mk pb tb sb hb cb fb =>
      change pa = pb at p
      subst pb
      obtain rfl := ca.injective cb e
      rfl

theorem greedy_profile {q : List ℕ} {t : Projection p} {u : Projection q}
    (a : Complete p t) (b : Complete q u) (ga : Greedy p t) (gb : Greedy q u)
    (pa : ∀ i ∈ p, 0 < i) (pb : ∀ i ∈ q, 0 < i) (s : p.sum = q.sum)
    (e : draw p t = draw q u) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons i q =>
      have := pb i (by simp)
      rw [List.sum_nil, List.sum_cons] at s
      omega
  | cons i p ih =>
    cases q with
    | nil =>
      have := pa i (by simp)
      rw [List.sum_nil, List.sum_cons] at s
      omega
    | cons j q =>
      have l := ga.longest
      rw [s, e] at l
      have eq : i = j := l.unique gb.longest
      subst j
      rw [List.sum_cons, List.sum_cons] at s
      have st := Nat.add_left_cancel s
      have d := a.split a.2.2.2.2.spec.1
      rw [st, e] at d
      have de := (d.unique (b.split b.2.2.2.2.spec.1)).2.2
      exact congrArg (List.cons i) (ih a.2.2.2.2 b.2.2.2.2 ga.2 gb.2
        (fun _ h => pa _ (List.mem_cons_of_mem _ h))
        (fun _ h => pb _ (List.mem_cons_of_mem _ h)) st de)

theorem encode_unique (a : Avoider n) (c : Code n) (g : Greedy c.profile c.projections)
    (e : decode c = a) : c = encode a := by
  have d := (decode_dots c).symm
  rw [e, ← (encode_spec a).2] at d
  exact Code.ext_of_draw (greedy_profile c.complete (encode a).complete g (encode_spec a).1
    c.positive (encode a).positive (c.sum.trans (encode a).sum.symm) d) d

theorem profile_bounds (pos : ∀ i ∈ p, 0 < i) :
    p.length ≤ p.sum ∧ ∀ i ∈ p, i ≤ p.sum := by
  induction p with
  | nil => simp
  | cons m p ih =>
    obtain ⟨l, b⟩ := ih (fun _ h => pos _ (List.mem_cons_of_mem _ h))
    have := pos m (by simp)
    rw [List.length_cons, List.sum_cons]
    refine ⟨by omega, fun i h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact (b _ h).trans (by omega)

theorem code_finite (n : ℕ) : Finite (Code n) := by
  let len (c : Code n) : Fin (n+1) :=
    ⟨c.profile.length, Nat.lt_succ_of_le ((profile_bounds c.positive).1.trans_eq c.sum)⟩
  let size (c : Code n) (i : Fin n) : Fin (n+1) :=
    if h : i.val < c.profile.length then
      ⟨c.profile[i.val], Nat.lt_succ_of_le
        (((profile_bounds c.positive).2 _ (List.getElem_mem h)).trans_eq c.sum)⟩
    else ⟨0, Nat.zero_lt_succ _⟩
  apply Finite.of_injective (fun c : Code n => (len c, size c, decode c))
  intro a b e
  obtain ⟨l, r⟩ := Prod.mk.inj e
  obtain ⟨f, d⟩ := Prod.mk.inj r
  apply Code.ext_of_draw
  · have eq : a.profile.length = b.profile.length := congrArg Fin.val l
    apply List.ext_getElem eq
    intro i hi hj
    have bound := ((profile_bounds a.positive).1.trans_eq a.sum)
    have h := congrArg Fin.val (congrFun f ⟨i, hi.trans_le bound⟩)
    simpa [size, hi, hj] using h
  · rw [← decode_dots a, ← decode_dots b, d]

theorem card_le_code (n : ℕ) : Growth1324.a n ≤ Nat.card (Code n) := by
  let _ := code_finite n
  exact Nat.card_le_card_of_injective _ (encode_injective n)

theorem zero_profile (c : Code 0) : c.profile = [] := by
  have pos := c.positive
  have sum := c.sum
  cases e : c.profile with
  | nil => rfl
  | cons m p =>
    rw [e, List.sum_cons] at sum
    rw [e] at pos
    have := pos m (by simp)
    omega

def emptyTrace : Fixed [] := ⟨fun i => Fin.elim0 i, trivial⟩

theorem empty_unique (t : Fixed []) : t = emptyTrace :=
  Subtype.ext (by funext i; exact Fin.elim0 i)

theorem empty_card : Nat.card (Fixed []) = 1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨emptyTrace, empty_unique⟩

theorem empty_encode (a : Avoider 0) :
    (encode a).profile = [] ∧ decode (encode a) = a :=
  ⟨zero_profile _, decode_encode _⟩

end Growth1324.Forest.Plot
