module

public import Growth1324.Lower.RoundedParents.Masks

@[expose] public section

/-! Projection of an auxiliary forest. Roots may be deleted. -/
namespace Growth1324.Lower.RoundedParents
open Growth1324.Forest.Trace TreeGaps
open Growth1324.Forest.Cuts (rank)
noncomputable section

variable {F G : Forest} {b c : Bits} {l n i : Nat}

/-- Count through the old parent, including the parent itself when retained. -/
def projected (F : Forest) (b : Bits) (n : Nat) := rank b true (parentRank F n)

def offset (b : Bits) (i : Nat) : Nat :=
  if h : i < b.count true then Classical.choose (occ_exists h) else 0

theorem offset_occ (h : i < b.count true) : Occ b true i (offset b i) := by
  rw [offset, dite_eq_left h]
  exact Classical.choose_spec (occ_exists h)

theorem projected_ordered (hb : b.length = size F) :
    Ordered (b.count true) (fun i => projected F b (offset b i)) := by
  constructor
  · intro j hj
    have h := offset_occ hj
    exact (Growth1324.Forest.Cuts.rank_mono b true (parent_le F (offset b j))).trans_eq (occ_iff.mp h).2
  intro i j ij hj le
  have u := offset_occ (ij.trans hj)
  have v := offset_occ hj
  have e : rank b true (offset b j) = j := (occ_iff.mp v).2
  have lt := (Growth1324.Forest.Cuts.rank_lt_cut u (j := offset b j)).mp (by rwa [e])
  have a : parentRank F (offset b j) ≤ offset b i :=
    le_of_not_gt fun q => (Growth1324.Forest.Cuts.rank_lt_cut u).mpr q |>.not_ge le
  exact Growth1324.Forest.Cuts.rank_mono b true ((parent_ordered F).2 _ _ lt
    (by rw [← hb]; exact (occ_bounds v).2) a)

/-- Actual ordered forest in preorder. Only masks of length size F are used. -/
def projectX (F : Forest) (b : Bits) : Forest :=
  if h : b.length = size F then Classical.choose (realize (projected_ordered h)) else []

theorem projectX_spec (hb : b.length = size F) :
    size (projectX F b) = b.count true ∧
    ∀ i, i < b.count true → parentRank (projectX F b) i = projected F b (offset b i) := by
  rw [projectX, dite_eq_left hb]
  exact Classical.choose_spec (realize (projected_ordered hb))

theorem size_X (hb : b.length = size F) : size (projectX F b) = b.count true :=
  (projectX_spec hb).1

theorem parent_X (hb : b.length = size F) (h : Occ b true l n) :
    parentRank (projectX F b) l = rank b true (parentRank F n) := by
  have hl := (occ_bounds h).1
  rw [(projectX_spec hb).2 l hl, occ_unique (offset_occ hl) h]
  rfl

theorem projected_twice (hb : b.length = size F) (hc : c.length = b.count true)
    (h : Occ b true l n) :
    projected (projectX F b) c l = projected F (liftMask b c) n := by
  rw [projected, projected, parent_X hb h, lift_rank hc]

/-- Nested selections agree as forests, including all matching data in their rows. -/
theorem compose_X (hb : b.length = size F) (hc : c.length = b.count true) :
    projectX (projectX F b) c = projectX F (liftMask b c) := by
  have hc' := hc.trans (size_X hb).symm
  have hd := (lift_length b c).trans hb
  apply forest_ext (by rw [size_X hc', size_X hd, lift_count hc])
  intro i hi
  rw [size_X hc'] at hi
  obtain ⟨l, hl⟩ := occ_exists hi
  obtain ⟨n, hn⟩ := occ_exists ((occ_bounds hl).2.trans_eq hc)
  rw [parent_X hc' hl, parent_X hd (lift_occ hc hn hl), parent_X hb hn, lift_rank hc]

theorem projectX_empty (hb : b.length = size F) (hz : b.count true = 0) :
    projectX F b = [] := empty_of_size ((size_X hb).trans hz)

theorem projectX_none (F : Forest) : projectX F (List.replicate (size F) false) = [] := by
  apply projectX_empty (by simp)
  have h := Growth1324.Forest.Cuts.binary_length (List.replicate (size F) false)
  simp at h
  omega

theorem projectX_all (F : Forest) : projectX F (List.replicate (size F) true) = F := by
  have len : (List.replicate (size F) true).length = size F := by simp
  have sz : size (projectX F (List.replicate (size F) true)) = size F := by
    rw [size_X len]; simp
  apply forest_ext sz
  intro i hi
  rw [sz] at hi
  have h : Occ (List.replicate (size F) true) true i i := by
    apply occ_iff.mpr
    simp [hi, Nat.min_eq_left hi.le]
  rw [parent_X len h]
  simp [rank, Nat.min_eq_left ((parent_le F i).trans hi.le)]

/-- Deleting the first root promotes its children to the auxiliary level. -/
theorem projectX_drop_root (hb : b.length = size F) :
    projectX [node F] (false :: b) = projectX F b := by
  have len : (false :: b).length = size [node F] := by
    rw [List.length_cons, hb, size_node]; rfl
  symm
  apply forest_ext (by rw [size_X hb, size_X len]; simp)
  intro i hi
  rw [size_X hb] at hi
  obtain ⟨n, h⟩ := occ_exists hi
  have hn := (occ_bounds h).2.trans_eq hb
  have h' : Occ (false :: b) true i (n+1) := by
    simpa [occ_iff] using h
  rw [parent_X hb h, parent_X len h', parent_child [] hn]
  simp [rank]

/-- Retaining the root transports the child projection without changing its order. -/
theorem projectX_node (hb : b.length = size F) :
    projectX [node F] (true :: b) = [node (projectX F b)] := by
  have len : (true :: b).length = size [node F] := by
    rw [List.length_cons, hb, size_node]; rfl
  symm
  apply forest_ext (by rw [size_node, size_X hb, size_X len, List.count_cons_self]; rfl)
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    rw [size_node, show size [] = 0 by rfl] at hi
    have lt : i < size (projectX F b) := by omega
    obtain ⟨n, h⟩ := occ_exists (lt.trans_eq (size_X hb))
    have hn := (occ_bounds h).2.trans_eq hb
    have h' : Occ (true :: b) true (i+1) (n+1) := by
      simpa [occ_iff] using h
    rw [parent_child [] lt, parent_X hb h, parent_X len h', parent_child [] hn]
    simp [rank]

end
end Growth1324.Lower.RoundedParents
