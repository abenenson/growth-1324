module

public import Growth1324.Forest.ReflectedEdge.Append

@[expose] public section

/-! Reflection and the obstruction to a crossing through the middle cut. -/
namespace Growth1324.Forest.ReflectedEdge
open Trace Bundle Cuts

variable {a b z : Triple} {u v : Bits} {s t i j k n : Nat} {x : Bool}

def flip (a : Triple) : Triple := ⟨mirror a.second, mirror a.first, mirror a.shuffle⟩

def glue (a b : Triple) := appendTriple a (flip b)

theorem flip_glue (a b : Triple) : flip (glue a b) = glue b a := by
  have m (u v : Bits) : mirror (u ++ mirror v) = v ++ mirror u := by
    rw [show mirror (u ++ mirror v) = mirror (mirror v) ++ mirror u by simp [mirror],
      mirror_mirror]
  simp only [flip, glue, appendTriple, m]

theorem mirror_count (u : Bits) (x : Bool) : (mirror u).count (!x) = u.count x := by
  induction u with
  | nil => rfl
  | cons y u ih =>
    rw [show mirror (y :: u) = mirror u ++ [!y] by simp [mirror], List.count_append, ih]
    cases x <;> cases y <;> simp

theorem agree_flip (h : Bundle.Agree a) : Bundle.Agree (flip a) := by
  exact ⟨(mirror_count a.second false).trans (h.2.trans (mirror_count a.shuffle false).symm),
    (mirror_count a.first true).trans (h.1.trans (mirror_count a.shuffle true).symm)⟩

theorem reverse_occ (h : Occ u x n i) :
    Occ (mirror u) (!x) (u.count x - (n+1)) (revPos u i) := by
  obtain ⟨l, r, rfl, rfl, rfl⟩ := h
  refine ⟨mirror r, mirror l, by simp [mirror], ?_, ?_⟩
  · rw [mirror_count, List.count_append, List.count_cons_self]
    omega
  · rw [mirror_length, revPos, List.length_append, List.length_cons]
    omega

theorem reverse_align (ha : Bundle.Agree a) (h : Aligned a x s i) :
    Aligned (flip a) (!x) (revPos a.shuffle s) (revPos (track a x) i) := by
  obtain ⟨n, p, q⟩ := h
  refine ⟨_, reverse_occ p, ?_⟩
  have c : a.shuffle.count x = (track a x).count x := by
    cases x
    · exact ha.2.symm
    · exact ha.1.symm
  rw [c, show track (flip a) (!x) = mirror (track a x) by cases x <;> rfl]
  exact reverse_occ q

def Conflict (z : Triple) (s t i j : Nat) : Prop :=
  s < t ∧ Aligned z true s i ∧ Aligned z false t j ∧ Late z i t ∧ Early z j s

theorem reverse_lt (h : i < j) (hj : j < u.length) : revPos u j < revPos u i := by
  unfold revPos
  omega

theorem reverse_nested {l : Nat} (h : Nested u i j k l) :
    Nested (mirror u) (revPos u j) (revPos u i) (revPos u l) (revPos u k) :=
  ⟨h.1.reflect, h.2.1.reflect, reverse_lt h.2.2.2 h.1.bound,
    reverse_lt h.2.2.1 (h.2.1.lt.trans h.2.1.bound)⟩

theorem reverse_conflict (ha : Bundle.Agree a) (h : Conflict a s t i j) :
    Conflict (flip a) (revPos a.shuffle t) (revPos a.shuffle s)
      (revPos a.second j) (revPos a.first i) := by
  obtain ⟨st, ai, aj, ⟨w, k, q, r, tw, ak, lk⟩, ⟨v, l, p, d, vs, al, el⟩⟩ := h
  exact ⟨reverse_lt st (aligned_bounds aj).1, reverse_align ha aj, reverse_align ha ai,
    ⟨_, _, _, _, reverse_lt vs (aligned_bounds ai).1, reverse_align ha al, reverse_nested el⟩,
    ⟨_, _, _, _, reverse_lt tw (aligned_bounds ak).1, reverse_align ha ak, reverse_nested lk⟩⟩

theorem height_head (hi : i ≤ u.length) : height (u ++ v) i = height u i := by
  simp only [height, List.take_append_of_le_length hi]

theorem height_tail (u v : Bits) (i : Nat) :
    height (u ++ v) (u.length+i) = balance u + height v i := by
  rw [height, List.take_length_add_append, balance_append]
  rfl

theorem height_end (u : Bits) : height u u.length = balance u := by simp [height]

theorem prefix_append (hu : Prefix u) (hv : Prefix v) : Prefix (u ++ v) := by
  intro k hk
  rw [List.length_append] at hk
  by_cases h : k ≤ u.length
  · rw [height_head h]
    exact hu _ h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
  rw [height_tail, ← height_end]
  exact add_nonneg (hu _ le_rfl) (hv _ (by omega))

theorem balanced_glue (hu : Prefix u) (hv : Prefix v) (eq : balance u = balance v) :
    Balanced (u ++ mirror v) := by
  rw [balanced_iff, height_end, balance_append, mirror_balance, eq]
  refine ⟨by omega, ?_⟩
  intro k hk
  rw [List.length_append, mirror_length] at hk
  by_cases h : k ≤ u.length
  · rw [height_head h]
    exact hu k h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
  rw [height_tail, mirror_height v (by omega), eq]
  have := hv (v.length-r) (by omega)
  omega

/-- Each earlier right close has a later cut in its row no higher than the
left open. Every ancestor surviving to this cut therefore has smaller rank. -/
def Separated (a : Triple) : Prop :=
  ∀ s i t j, Aligned a true s i → Aligned a false t j → t < s →
    ∃ k, j < k ∧ k ≤ a.second.length ∧ height a.second k ≤ height a.first i

theorem separated_append (ha : Bundle.Agree a) (hb : Bundle.Agree b) (g : Separated a)
    (p : Prefix b.first) (eq : balance a.second + balance b.second ≤ balance a.first) :
    Separated (appendTriple a b) := by
  intro s i t j ai aj ts
  rcases aligned_split ha hb ai with ai' | ⟨r, d, rfl, ei, ad⟩
  · obtain ⟨hs, hi⟩ := aligned_bounds ai'
    change i < a.first.length at hi
    obtain ⟨k, jk, e, h⟩ := g _ _ _ _ ai' (aligned_head ha hb aj (Or.inl (ts.trans hs))) ts
    refine ⟨k, jk, by simp only [appendTriple, List.length_append]; omega, ?_⟩
    simp only [appendTriple, height_head hi.le, height_head e, h]
  · change i = a.first.length + d at ei
    have hd : d < b.first.length := (aligned_bounds ad).2
    refine ⟨_, (aligned_bounds aj).2, le_rfl, ?_⟩
    change height (a.second ++ b.second) (a.second ++ b.second).length ≤
      height (a.first ++ b.first) i
    rw [height_end, balance_append, ei, height_tail]
    exact eq.trans (le_add_of_nonneg_right (p d hd.le))

theorem conflict_rank (ha : PartialTest a) (hb : Bundle.Agree b) (g : Separated a)
    (h : Conflict (appendTriple a b) s t i j) (hs : s < a.shuffle.length) :
    a.shuffle.length ≤ t ∧
      height (a.second ++ b.second) (j+1) < height (a.first ++ b.first) i := by
  obtain ⟨st, ai, aj, late, early⟩ := h
  have ai' := aligned_head ha.1 hb ai (Or.inl hs)
  have ht : a.shuffle.length ≤ t := by
    by_contra! hlt
    have aj' := aligned_head ha.1 hb aj (Or.inl hlt)
    exact ha.2 _ _ _ _ st ai' aj' ⟨late_head ha.1 hb ai' (Or.inr late),
      Or.inr (early_head ha.1 hb (aligned_bounds aj').2 early)⟩
  obtain ⟨_, d, _, ej, _⟩ := aligned_tail ha.1 hb aj (Or.inl ht)
  change j = a.second.length + d at ej
  obtain ⟨w, k, p, r, ws, ak, outer, inner, pr, _⟩ := early
  obtain ⟨m, km, em, low⟩ := g _ _ _ _ ai' (aligned_head ha.1 hb ak (Or.inl (ws.trans hs))) ws
  have rk := inner.lt
  have lt := outer.above m (by omega) (by omega)
  have back := outer.back
  simp only [appendTriple] at lt back
  rw [height_head em] at lt
  have hi : i < a.first.length := (aligned_bounds ai').2
  rw [height_head hi.le, back]
  exact ⟨ht, lt.trans_le low⟩

theorem no_cross (ha : PartialTest a) (hb : PartialTest b) (ga : Separated a)
    (gb : Separated b) (c : Complete (glue a b)) : ¬ Crossing (glue a b) := by
  rintro ⟨s, t, i, j, st, ai, aj, l, e⟩
  have h : Conflict (glue a b) s t i j := ⟨st, ai, aj, l, e⟩
  have r := reverse_conflict c.1 h
  rw [flip_glue] at r
  have ht : a.shuffle.length ≤ t := by
    by_contra! lt
    exact lt.not_ge (conflict_rank ha (agree_flip hb.1) ga h (st.trans lt)).1
  have hrev (k : Nat) (le : a.shuffle.length ≤ k) (lt : k < (glue a b).shuffle.length) :
      revPos (glue a b).shuffle k < b.shuffle.length := by
    simp only [glue, appendTriple, flip, revPos, List.length_append, mirror_length] at lt ⊢
    omega
  have rev := conflict_rank hb (agree_flip ha.1) gb r
    (hrev t ht (aligned_bounds aj).1)
  have hs : s < a.shuffle.length := lt_of_not_ge fun le =>
    (hrev s le (aligned_bounds ai).1).not_ge rev.1
  have fwd := (conflict_rank ha (agree_flip hb.1) ga h hs).2
  have inv : height (flip (glue a b)).second (revPos (glue a b).first i + 1) <
      height (flip (glue a b)).first (revPos (glue a b).second j) := by
    rw [flip_glue]
    exact rev.2
  change height (glue a b).second (j+1) < height (glue a b).first i at fwd
  generalize glue a b = z at c ai aj inv fwd
  have hi : i < z.first.length := (aligned_bounds ai).2
  have hj : j < z.second.length := (aligned_bounds aj).2
  have zero (w : Bits) (hw : Balanced w) : balance w = 0 := by
    rw [← height_end]
    exact ((balanced_iff w).mp hw).1
  simp only [flip, revPos] at inv
  rw [mirror_height _ (by omega), mirror_height _ (by omega),
    show z.first.length - (z.first.length - (i+1) + 1) = i by omega,
    show z.second.length - (z.second.length - (j+1)) = j+1 by omega,
    zero _ c.2.1, zero _ c.2.2, sub_zero, sub_zero] at inv
  exact inv.not_ge fwd.le

/-- Every cut after an unmatched open has height strictly above the height just before that open. -/
theorem rank_strict (o : UnmatchedOpen u i) (ij : i < j) (hj : j ≤ u.length) :
    height u i < height u j :=
  (unmatched_open_iff.mp o).above le_rfl j ij hj

theorem pair_by_rank (o : UnmatchedOpen u i) (p : UnmatchedOpen v j)
    (eq : balance u = balance v) (same : height u i = height v j) :
    Pair (u ++ mirror v) i (u.length + revPos v j) := by
  have hi := (unmatched_open_iff.mp o).2.1
  have hj := (unmatched_open_iff.mp p).2.1
  have shift (r : Nat) (hr : r ≤ v.length) :
      height (u ++ mirror v) (u.length+r) = height v (v.length-r) := by
    rw [height_tail, mirror_height v hr, eq]
    omega
  unfold revPos
  refine ⟨by omega, by rw [List.length_append, mirror_length]; omega, ?_, ?_⟩
  · rw [Nat.add_assoc, shift _ (by omega), height_head hi.le, same,
      show v.length - (v.length - (j+1) + 1) = j by omega]
  · intro k ik hk
    rw [height_head hi.le]
    by_cases le : k ≤ u.length
    · rw [height_head le]
      exact rank_strict o ik le
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge le)
    rw [shift _ (by omega), same]
    exact rank_strict p (by omega) (by omega)

end Growth1324.Forest.ReflectedEdge
