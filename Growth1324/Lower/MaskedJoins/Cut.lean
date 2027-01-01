module

public import Growth1324.Lower.MaskedJoins.Crossing

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open Growth1324.Forest.Trace TreeGaps
open Growth1324.Forest.Cuts (rank rank_lt_cut rank_step)

variable {F G D I : Forest} {s u v : Bits} {a q l t i : Nat} {b : Bool}

theorem rank_shift (L R : Bits) (h : i ≤ u.length) :
    rank (L ++ u ++ R) b (L.length+i) = L.count b + rank u b i := by
  rw [rank, List.append_assoc, List.take_length_add_append,
    List.take_append_of_le_length h, List.count_append]

theorem pre_root (A : Forest) (x : Tree) (B : Forest) :
    Pre (A ++ x :: B) (size A) (size A + half x) := by
  obtain ⟨j, p, e⟩ := outer_pair x
  have k : rank x.val true j = half x := by
    have h := congrArg (List.count true) (List.take_concat_get' x.val j p.bound)
    rw [e, List.take_length, (List.getElem?_eq_some_iff.mp p.ends.2.1).choose_spec,
      (tree_counts x).1] at h
    simpa [rank] using h
  unfold Pre
  rw [row_append, row_cons, ← List.append_assoc]
  refine ⟨_, _, Growth1324.Forest.Cuts.pair_shift _ _ p, ?_, ?_⟩
  · rw [rank_shift _ _ (Nat.zero_le _), row_count]
    simp [rank]
  · rw [rank_shift _ _ p.bound.le, row_count, k]

theorem post_root (D G : Forest) : Post (node D :: G) 0 (size D) := by
  let p := wrap_pair (row D) (row_balanced D)
  refine ⟨0, (row D).length+1, ?_, rfl, ?_⟩
  · rw [row_cons]
    exact (Growth1324.Forest.ReflectedEdge.pair_head p.bound).mpr p
  · rw [row_cons, rank, List.take_append_of_le_length
      (show (row D).length+1 ≤ (node D).val.length from p.bound.le)]
    change ((true :: (row D ++ [false])).take ((row D).length+1)).count false = _
    simp [row_count]

theorem post_inner (p : Post D q l) : Post [node D] q l := by
  obtain ⟨i, j, h, rfl, rfl⟩ := p
  unfold Post
  rw [row_cons, show row [] = [] from rfl, List.append_nil]
  rw [show (node D).val = [true] ++ row D ++ [false] from rfl]
  refine ⟨_, _, Growth1324.Forest.Cuts.pair_shift [true] [false] h, ?_, ?_⟩
  · rw [rank_shift _ _ (h.lt.trans h.bound).le]
    simp
  · rw [rank_shift _ _ h.bound.le]
    simp

theorem post_exists (h : l < size D) : ∃ q, Post D q l := by
  obtain ⟨j, o⟩ := occ_exists (h.trans_eq (row_count D false).symm)
  obtain ⟨i, p⟩ := (row_balanced D).paired.2 _ (occ_iff.mp o).1
  exact ⟨_, i, j, p, rfl, (occ_iff.mp o).2⟩

theorem post_unique {r : Nat} (p : Post D q l) (p' : Post D r l) : q = r := by
  obtain ⟨i, j, h, rfl, e⟩ := p
  obtain ⟨i', j', h', rfl, e'⟩ := p'
  have a : Occ (row D) false l j := occ_iff.mpr ⟨h.ends.2.1, e⟩
  obtain rfl := occ_unique a (occ_iff.mpr ⟨h'.ends.2.1, e'⟩)
  rw [h.unique_open h']

/-- Only roots of the active list count. An enclosing open is already
outside this shuffle and does not give a straddling tree here. -/
theorem first_boundary (h : Legal F (node D :: G) s) (start : s[0]? = some false)
    (o : Occ s false (size D) t) : Boundary F (rank s true t) := by
  have le := (rank_bound s true t).trans_eq (join_iff.mpr h.1).1
  by_contra bad
  obtain ⟨A, x, B, rfl, lo, hi⟩ := (inside_iff le).mp bad
  obtain ⟨i, xi⟩ := occ_exists (lo.trans_le (rank_bound s true t))
  have z := legal_guard h _ _ _ (post_root D G) o _ _ _ (pre_root A x B) xi lo hi
  have pos : 0 < i := Nat.pos_of_ne_zero fun e => by
    subst i
    have := (occ_iff.mp xi).1
    rw [start] at this
    contradiction
  exact z.not_gt (earlier start pos)

theorem occ_extend (o : Occ u b a i) (v : Bits) : Occ (u ++ v) b a i := by
  obtain ⟨L, R, rfl, rfl, rfl⟩ := o
  exact ⟨L, R ++ v, by simp, rfl, rfl⟩

theorem occ_shrink (o : Occ (u ++ v) b a i) (h : a < u.count b) : Occ u b a i := by
  obtain ⟨j, p⟩ := occ_exists h
  rwa [occ_unique o (occ_extend p v)]

theorem rank_extend {c : Bool} (o : Occ u b a i) (v : Bits) :
    rank (u ++ v) c i = rank u c i := by
  rw [rank, List.take_append_of_le_length (List.getElem?_eq_some_iff.mp (occ_iff.mp o).1).choose.le]

theorem join_wrap (h : Join I D u) : Join I [node D] (u ++ [false]) := by
  simp [Join, h.1, h.2, size_cons, half_node, show size [] = 0 from rfl]

/-- The last close adds no test. No open remains in this prefix. -/
theorem legal_wrap (h : Join I D u) :
    Legal I [node D] (u ++ [false]) ↔ Legal I D u := by
  constructor
  · intro p
    apply guard_legal h
    intro q l t post yt a z i pre xi lo hi
    have g := legal_guard p _ _ _ (post_inner post) (occ_extend yt [false]) _ _ _
      pre (occ_extend xi [false])
    rw [rank_extend yt, rank_extend xi] at g
    exact g lo hi
  · intro p
    apply guard_legal (join_wrap h)
    intro q l t post yt a z i pre xi lo hi
    have bound := post.bound
    rw [size_cons, half_node, show size [] = 0 from rfl] at bound
    by_cases e : l = size D
    · subst l
      have eq := occ_unique yt (show Occ (u ++ [false]) false (size D) u.length from
        ⟨u, [], rfl, h.2, rfl⟩)
      rw [eq, rank, List.take_left, h.1] at hi
      exact False.elim (pre.bound.not_gt hi)
    have lt : l < size D := by omega
    obtain ⟨r, pr⟩ := post_exists lt
    obtain rfl := post_unique post (post_inner pr)
    have y := occ_shrink yt (lt.trans_eq h.2.symm)
    have x := occ_shrink xi ((lo.trans hi).trans_le (pre.bound.trans_eq h.1.symm))
    rw [rank_extend y] at lo hi
    rw [rank_extend x]
    exact legal_guard p _ _ _ pr y _ _ _ pre x lo hi

end Growth1324.Lower.MaskedJoins
