module

public import Growth1324.Lower.RoundedParents.Order

@[expose] public section

/-! Characterization and uniqueness of finite preorder parent arrays. -/
namespace Growth1324.Lower.RoundedParents
open TreeGaps

variable {A B F G : Forest} {m n i j : Nat} {P : Nat → Nat}

/-- If j has a parent, all intervening vertices are inside its subtree. -/
def Ordered (m : Nat) (P : Nat → Nat) : Prop :=
  (∀ j, j < m → P j ≤ j) ∧
  ∀ i j, i < j → j < m → P j ≤ i → P j ≤ P i

theorem parent_ordered (F : Forest) : Ordered (size F) (parentRank F) := by
  refine ⟨fun j _ => parent_le F j, ?_⟩
  intro i j ij _ hi
  by_cases e : parentRank F j = 0
  · omega
  obtain ⟨a, z, he, p, hz⟩ := parent_spec e
  rw [he]
  exact ancestor_le p (by omega) (by omega)

theorem parent_tail (A : Forest) (hn : n < size B) :
    parentRank (node A :: B) (size A + 1 + n) =
      shift (size A + 1) (parentRank B n) := by
  have e : size [node A] = size A + 1 := by rw [size_node]; rfl
  have h := parent_right [node A] hn
  rw [e] at h
  exact h

theorem empty_of_size (h : size F = 0) : F = [] := by
  cases F with
  | nil => rfl
  | cons a F =>
    rw [size_cons] at h
    have := (tree_counts a).2.2
    omega

theorem first_size_le {C D : Forest} (len : size (node A :: B) = size (node C :: D))
    (eq : ∀ n, n < size (node A :: B) →
      parentRank (node A :: B) n = parentRank (node C :: D) n) :
    size C ≤ size A := by
  rw [size_node, size_node] at len
  by_contra! lt
  have h := eq (size A + 1) (by rw [size_node]; omega)
  have q := parent_tail A (by omega : 0 < size B)
  rw [parent_zero, shift, ite_eq_left rfl, Nat.add_zero] at q
  rw [q, parent_child D lt] at h
  omega

/-- Parent equality is only needed on the actual vertex offsets. -/
theorem forest_ext (len : size F = size G)
    (eq : ∀ n, n < size F → parentRank F n = parentRank G n) : F = G := by
  induction F using (measure size).wf.induction generalizing G with
  | h F ih =>
    cases F with
    | nil => exact (empty_of_size len.symm).symm
    | cons a B =>
      cases G with
      | nil => exact empty_of_size len
      | cons c D =>
        obtain ⟨A, rfl⟩ := children a
        obtain ⟨C, rfl⟩ := children c
        have ac := le_antisymm (first_size_le len.symm
          (fun n hn => (eq n (by rwa [len])).symm)) (first_size_le len eq)
        rw [size_node, size_node] at len
        have u := ih A (show size A < size (node A :: B) by rw [size_node]; omega)
          ac (by
            intro n hn
            have h := eq (n+1) (by rw [size_node]; omega)
            rw [parent_child B hn, parent_child D (by omega)] at h
            omega)
        subst C
        have v := ih B (show size B < size (node A :: B) by rw [size_node]; omega)
          (show size B = size D by omega) (by
            intro n hn
            have h := eq (size A + 1 + n) (by rw [size_node]; omega)
            rw [parent_tail A hn, parent_tail A (by omega), shift, shift] at h
            split at h <;> split at h <;> omega)
        rw [v]

/-- Split after the first tree, at the first later zero or the end. -/
theorem split_ordered (h : Ordered m P) (hm : 0 < m) :
    ∃ k, 0 < k ∧ k ≤ m ∧ (∀ i, 0 < i → i < k → 0 < P i) ∧
      ∀ i, k ≤ i → i < m → P i = 0 ∨ k < P i := by
  classical
  have ex : ∃ k, 0 < k ∧ (k = m ∨ P k = 0) := ⟨m, hm, .inl rfl⟩
  obtain ⟨hk, e⟩ := Nat.find_spec ex
  refine ⟨_, hk, Nat.find_min' ex ⟨hm, .inl rfl⟩, ?_, ?_⟩
  · intro i hi ik
    exact Nat.pos_of_ne_zero (fun a => Nat.find_min ex ik ⟨hi, .inr a⟩)
  · intro i ki im
    have he : P (Nat.find ex) = 0 := e.resolve_left (by omega)
    rcases ki.eq_or_lt with rfl | lt
    · exact .inl he
    by_cases a : P i ≤ Nat.find ex
    · have := h.2 _ _ lt im a
      omega
    · omega

/-- Every ordered array is realized in the original primitive-contour carrier. -/
theorem realize (h : Ordered m P) :
    ∃ F, size F = m ∧ ∀ i, i < m → parentRank F i = P i := by
  induction m using Nat.strongRecOn generalizing P with
  | ind m ih =>
    by_cases hm : m = 0
    · subst m
      exact ⟨[], rfl, by omega⟩
    obtain ⟨k, hk, km, pos, gap⟩ := split_ordered h (by omega)
    have c : Ordered (k-1) (fun i => P (i+1) - 1) := by
      simp only [Ordered]
      constructor
      · intro j hj
        have := h.1 (j+1) (by omega)
        omega
      · intro i j ij jm le
        have := h.2 (i+1) (j+1) (by omega) (by omega) (by omega)
        omega
    have d : Ordered (m-k) (fun i => P (k+i) - k) := by
      simp only [Ordered]
      constructor
      · intro j hj
        have := h.1 (k+j) (by omega)
        omega
      · intro i j ij jm le
        have := h.2 (k+i) (k+j) (by omega) (by omega) (by omega)
        omega
    obtain ⟨A, ha, ea⟩ := ih _ (by omega) c
    obtain ⟨B, hb, eb⟩ := ih _ (by omega) d
    have ka : k = size A + 1 := by omega
    refine ⟨node A :: B, by rw [size_node]; omega, ?_⟩
    intro i im
    by_cases ik : i < k
    · cases i with
      | zero => rw [parent_zero]; exact (Nat.eq_zero_of_le_zero (h.1 0 im)).symm
      | succ i =>
        rw [parent_child B (by omega), ea i (by omega)]
        have := pos (i+1) (by omega) ik
        omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ik)
    have := gap (k+j) (by omega) im
    rw [ka, parent_tail A (by omega), eb j (by omega), ← ka, shift]
    split <;> omega

end Growth1324.Lower.RoundedParents
