module

public import Growth1324.Lower.DecoratedStacks.Painting

@[expose] public section

/-! Transport of individual matched endpoints. The map on natural numbers
is used only on letter positions, with an increasing extension past the end. -/
namespace Growth1324.Lower.DecoratedStacks
open Growth1324.Forest.Trace TreeGaps Growth1324.Forest.ReflectedEdge

structure Preserves (u x : Bits) (f : ℕ → ℕ) : Prop where
  strict : StrictMono f
  pairs : ∀ {i j}, Pair u i j → Pair x (f i) (f j)
  closes : ∀ {k j}, Occ u false k j → Occ x false k (f j)
  count : x.count false = u.count false

variable {u v x : Bits} {f : ℕ → ℕ} {i j m n : ℕ}

def insertAfter (a n : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  if i < a then i else a + n + f (i-a)

theorem Preserves.prepend (e : Preserves v x f) (bal : Balanced u) (n : ℕ) :
    Preserves (u ++ v) (u ++ (dots n ++ x)) (insertAfter u.length n f) := by
  have len := show (dots n).length = n by simp [dots]
  refine ⟨?_, ?_, ?_, by simp [dots, List.count_replicate, e.count]⟩
  · intro i j lt
    unfold insertAfter
    split <;> split
    · exact lt
    · omega
    · omega
    · exact Nat.add_lt_add_left (e.strict (by omega)) _
  · intro i j p
    by_cases hi : i < u.length
    · have hj := Growth1324.Forest.Cuts.safe_left (Growth1324.Forest.Cuts.plain_balanced bal true) v i j p hi
      rw [insertAfter, ite_eq_left hi, insertAfter, ite_eq_left hj]
      exact (pair_head hj).mpr ((pair_head hj).mp p)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ a).trans p.lt.le)
    have q := e.pairs (pair_tail.mp p)
    have q' := (pair_tail (u := dots n)).mpr q
    have q'' := (pair_tail (u := u)).mpr q'
    simpa [insertAfter, len, Nat.add_assoc] using q''
  · intro k j h
    rw [occ_iff] at h ⊢
    by_cases hj : j < u.length
    · rw [insertAfter, ite_eq_left hj, List.getElem?_append_left hj,
        List.take_append_of_le_length hj.le]
      rwa [List.getElem?_append_left hj, List.take_append_of_le_length hj.le] at h
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.take_length_add_append, List.count_append] at h
    have q := e.closes (occ_iff.mpr ⟨h.1, rfl⟩)
    have q' := Growth1324.Forest.Cuts.occ_shift (u ++ dots n) [] q
    rw [List.append_nil, List.append_assoc, List.count_append, List.length_append, len,
      show (dots n).count false = 0 by simp [dots, List.count_replicate], Nat.add_zero, h.2] at q'
    simpa [insertAfter] using occ_iff.mp q'

theorem Drawing.preserves {F G : Forest} {s w : Bits} {l : List ℕ} {t : Tags}
    (a : Drawing F G s l x w t) : ∃ f, Preserves (row F) x f := by
  induction a with
  | nil => exact ⟨id, strictMono_id, fun p => p, fun h => h, rfl⟩
  | @step A C F G u v x w l t legal one n tail ih =>
    obtain ⟨f, e⟩ := ih
    rw [row_append]
    exact ⟨_, e.prepend (row_balanced A) n⟩

theorem Preserves.old (e : Preserves u x f) (bal : Balanced u) (p : Pair x i j) :
    ∃ a b, Pair u a b ∧ f a = i ∧ f b = j := by
  have occ : Occ x false ((x.take j).count false) j := occ_iff.mpr ⟨p.ends.2.1, rfl⟩
  have lt := Growth1324.Forest.Cuts.rank_lt occ
  rw [e.count] at lt
  obtain ⟨b, hb⟩ := occ_exists lt
  have eq := occ_unique (e.closes hb) occ
  obtain ⟨a, q⟩ := bal.paired.2 b (occ_iff.mp hb).1
  have q' := e.pairs q
  rw [eq] at q'
  exact ⟨a, b, q, q'.unique_open p, eq⟩

theorem Preserves.pair_iff (e : Preserves u x f) (bal : Balanced u) :
    Pair x (f i) (f j) ↔ Pair u i j := by
  refine ⟨fun h => ?_, e.pairs⟩
  obtain ⟨a, b, p, ea, eb⟩ := e.old bal h
  rwa [e.strict.injective ea, e.strict.injective eb] at p

theorem Preserves.nested_iff (e : Preserves u x f) (bal : Balanced u) :
    Nested x (f i) (f j) (f m) (f n) ↔ Nested u i j m n := by
  simp only [Nested, e.pair_iff bal, e.strict.lt_iff_lt]

theorem Preserves.unmatched_iff (e : Preserves u x f) (bal : Balanced u) :
    UnmatchedOpen x i ↔ x[i]? = some true ∧ ¬ ∃ a, a < u.length ∧ f a = i := by
  constructor
  · rintro ⟨op, no⟩
    refine ⟨op, ?_⟩
    rintro ⟨a, ha, rfl⟩
    cases bit : u[a] with
    | true =>
      obtain ⟨b, p⟩ := bal.paired.1 a ((List.getElem?_eq_getElem ha).trans (congrArg some bit))
      exact no ⟨_, e.pairs p⟩
    | false =>
      have cl := (List.getElem?_eq_getElem ha).trans (congrArg some bit)
      have bad := (occ_iff.mp (e.closes (occ_iff.mpr ⟨cl, rfl⟩))).1
      simp [op] at bad
  · rintro ⟨op, fresh⟩
    refine ⟨op, ?_⟩
    rintro ⟨j, p⟩
    obtain ⟨a, b, q, eq, _⟩ := e.old bal p
    exact fresh ⟨a, q.lt.trans q.bound, eq⟩

end Growth1324.Lower.DecoratedStacks
