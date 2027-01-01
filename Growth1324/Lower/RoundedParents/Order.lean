module

public import Growth1324.Lower.TreeGaps

@[expose] public section

/-! Preorder intervals and the parent action of a primitive contour. -/
namespace Growth1324.Lower.RoundedParents
open Growth1324.Forest.Trace TreeGaps
open Growth1324.Forest.Cuts (rank)
open scoped Classical

variable {A B F G : Forest} {a z n i j : Nat}

theorem primitive_tree (F : Forest) : Primitive (Growth1324.Forest.Cuts.tree (row F)) := by
  refine ⟨Growth1324.Forest.Cuts.tree_balanced (row_balanced F), by simp [Growth1324.Forest.Cuts.tree], ?_⟩
  intro k hk kl h
  have ht := (Growth1324.Forest.Cuts.tree_root (row_balanced F)).1
  have len : (Growth1324.Forest.Cuts.tree (row F)).length = (row F).length + 1 + 1 := by simp [Growth1324.Forest.Cuts.tree]
  have pos := ht.above k hk (by omega)
  simp [height, balance, h.1] at pos

/-- Enclose the given ordered list of children by one matched pair. -/
def node (F : Forest) : Tree := ⟨_, primitive_tree F⟩

theorem children (t : Tree) : ∃ F, t = node F := by
  obtain ⟨w, hw⟩ := t
  cases w with
  | nil => exact (Nat.lt_irrefl _ hw.2.1).elim
  | cons x w =>
    cases x with
    | false => have h := hw.1.2 1 (by simp); simp at h
    | true =>
      obtain ⟨k, p⟩ := hw.1.paired.1 0 rfl
      obtain ⟨_, _, e, b⟩ := pair_iff.mp p
      obtain ⟨l, r, eq, _, len⟩ := occ_iff.mpr ⟨e, rfl⟩
      cases l with
      | nil => simp at eq
      | cons y v =>
        rw [List.cons_append] at eq
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        simp [← len, interior] at b
        obtain ⟨F, hF, _⟩ := parse b
        have h : true :: (v ++ false :: r) = Growth1324.Forest.Cuts.tree v ++ r := by simp [Growth1324.Forest.Cuts.tree]
        have hr : r = [] := by
          by_contra ne
          apply hw.2.2 (Growth1324.Forest.Cuts.tree v).length (by simp [Growth1324.Forest.Cuts.tree])
          · rw [h, List.length_append]
            exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil ne)
          · rw [h, List.take_left]
            exact Growth1324.Forest.Cuts.tree_balanced b
        exact ⟨F, Subtype.ext (by simp [node, hF, hr, Growth1324.Forest.Cuts.tree])⟩

theorem half_node (A : Forest) : half (node A) = size A + 1 := by
  rw [← (tree_counts (node A)).1]
  simp [node, Growth1324.Forest.Cuts.tree, List.count_append, row_count]

theorem size_node (A B : Forest) : size (node A :: B) = size A + 1 + size B := by
  rw [size_cons, half_node]

def Pre (F : Forest) (a z : Nat) : Prop :=
  ∃ i j, Pair (row F) i j ∧ rank (row F) true i = a ∧ rank (row F) true j = z

/-- One-based rank of the last strict ancestor of the open at offset n, or zero. -/
noncomputable def parentRank (F : Forest) (n : Nat) : Nat :=
  Nat.findGreatest (fun k => ∃ a z, k = a+1 ∧ Pre F a z ∧ n < z) n

theorem parent_le (F : Forest) (n : Nat) : parentRank F n ≤ n :=
  Nat.findGreatest_le _

theorem parent_zero (F : Forest) : parentRank F 0 = 0 := rfl

theorem parent_spec (h : parentRank F n ≠ 0) :
    ∃ a z, parentRank F n = a+1 ∧ Pre F a z ∧ n < z := by
  unfold parentRank at *
  exact Nat.findGreatest_of_ne_zero rfl h

theorem ancestor_le (p : Pre F a z) (ha : a < n) (hz : n < z) :
    a+1 ≤ parentRank F n :=
  Nat.le_findGreatest ha ⟨a, z, rfl, p, hz⟩

theorem pre_unique {y : Nat} (p : Pre F a z) (q : Pre F a y) : z = y := by
  obtain ⟨i, j, h, e, rfl⟩ := p
  obtain ⟨k, l, g, f, rfl⟩ := q
  have ik := occ_unique (occ_iff.mpr ⟨h.ends.1, e⟩) (occ_iff.mpr ⟨g.ends.1, f⟩)
  subst k
  rw [h.unique_close g]

theorem pre_exists (ha : a < size F) : ∃ z, Pre F a z ∧ z ≤ size F := by
  rw [← row_count F true] at ha
  obtain ⟨i, hi⟩ := occ_exists ha
  obtain ⟨j, p⟩ := (row_balanced F).paired.1 i (occ_iff.mp hi).1
  refine ⟨_, ⟨i, j, p, (occ_iff.mp hi).2, rfl⟩, ?_⟩
  have h := Growth1324.Forest.Cuts.rank_mono (row F) true p.bound.le
  rwa [rank, rank, List.take_length, row_count] at h

theorem pre_frame (p : Pre F a z) (u v : Bits) (eq : row G = u ++ row F ++ v) :
    Pre G (u.count true + a) (u.count true + z) := by
  obtain ⟨i, j, h, rfl, rfl⟩ := p
  have step (k : Nat) (hk : k ≤ (row F).length) :
      rank (row G) true (u.length+k) = u.count true + rank (row F) true k := by
    rw [eq, rank, List.append_assoc, List.take_length_add_append,
      List.take_append_of_le_length hk, List.count_append]
  exact ⟨_, _, eq.symm ▸ Growth1324.Forest.Cuts.pair_shift u v h, step i (h.lt.trans h.bound).le,
    step j h.bound.le⟩

theorem pre_append_left (p : Pre F a z) (G : Forest) : Pre (F ++ G) a z := by
  simpa using pre_frame (G := F ++ G) p [] (row G) (by simp [row_append])

theorem pre_append_right (F : Forest) (p : Pre G a z) :
    Pre (F ++ G) (size F + a) (size F + z) := by
  simpa [row_count] using pre_frame (G := F ++ G) p (row F) [] (by simp [row_append])

theorem pre_root (A B : Forest) : Pre (node A :: B) 0 (size A + 1) := by
  apply pre_append_left (F := [node A]) _ B
  have p := (Growth1324.Forest.Cuts.tree_root (row_balanced A)).1
  have eq : row [node A] = Growth1324.Forest.Cuts.tree (row A) := by simp [row, node]
  unfold Pre
  rw [eq]
  refine ⟨_, _, p, rfl, ?_⟩
  rw [(Growth1324.Forest.Cuts.interval_count p).1, (Growth1324.Forest.Cuts.tree_root (row_balanced A)).2, row_count]
  simp [rank, Nat.add_comm]

theorem pre_child (p : Pre A a z) (B : Forest) : Pre (node A :: B) (a+1) (z+1) := by
  simpa [Nat.add_comm] using pre_frame (G := node A :: B) p [true] (false :: row B)
    (by simp [row_cons, node, Growth1324.Forest.Cuts.tree])

theorem parent_child (B : Forest) (hn : n < size A) :
    parentRank (node A :: B) (n+1) = parentRank A n + 1 := by
  have root := ancestor_le (pre_root A B) (n := n+1) (by omega) (by omega)
  apply le_antisymm
  · obtain ⟨a, z, e, p, hz⟩ := parent_spec (by omega : parentRank (node A :: B) (n+1) ≠ 0)
    have := parent_le (node A :: B) (n+1)
    cases a with
    | zero => omega
    | succ a =>
      obtain ⟨y, q, _⟩ := pre_exists (by omega : a < size A)
      have := pre_unique p (pre_child q B)
      have := ancestor_le q (n := n) (by omega) (by omega)
      omega
  · by_cases e : parentRank A n = 0
    · omega
    obtain ⟨a, z, ha, p, hz⟩ := parent_spec e
    have := parent_le A n
    have := ancestor_le (pre_child p B) (n := n+1) (by omega) (by omega)
    omega

/-- Appending on the right leaves the earlier parent ranks unchanged. -/
theorem parent_left (G : Forest) (hn : n < size F) :
    parentRank (F ++ G) n = parentRank F n := by
  apply le_antisymm
  · by_cases h : parentRank (F ++ G) n = 0
    · omega
    obtain ⟨a, z, e, p, hz⟩ := parent_spec h
    have := parent_le (F ++ G) n
    obtain ⟨y, q, _⟩ := pre_exists (by omega : a < size F)
    have := pre_unique p (pre_append_left q G)
    have := ancestor_le q (n := n) (by omega) (by omega)
    omega
  · by_cases h : parentRank F n = 0
    · omega
    obtain ⟨a, z, e, p, hz⟩ := parent_spec h
    have := parent_le F n
    have := ancestor_le (pre_append_left p G) (n := n) (by omega) hz
    omega

def shift (k p : Nat) := if p = 0 then 0 else k + p

theorem parent_right (F : Forest) (hn : n < size G) :
    parentRank (F ++ G) (size F + n) = shift (size F) (parentRank G n) := by
  unfold shift
  apply le_antisymm
  · by_cases h : parentRank (F ++ G) (size F + n) = 0
    · omega
    obtain ⟨a, z, e, p, hz⟩ := parent_spec h
    have := parent_le (F ++ G) (size F + n)
    by_cases ha : a < size F
    · obtain ⟨y, q, hy⟩ := pre_exists ha
      have := pre_unique p (pre_append_left q G)
      omega
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ha)
    obtain ⟨y, q, _⟩ := pre_exists (by omega : b < size G)
    have := pre_unique p (pre_append_right F q)
    have := ancestor_le q (n := n) (by omega) (by omega)
    split <;> omega
  · split
    · omega
    next h =>
      obtain ⟨a, z, e, p, hz⟩ := parent_spec h
      have := parent_le G n
      have := ancestor_le (pre_append_right F p) (n := size F+n) (by omega) (by omega)
      omega

end Growth1324.Lower.RoundedParents
