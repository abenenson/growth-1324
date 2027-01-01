module

public import Growth1324.Lower.RoundedParents.Roots
public import Growth1324.Lower.MaskedJoins

@[expose] public section

/-! The open interval cannot end while its intermediate parents still lie inside. -/
namespace Growth1324.Lower.RoundedParents
open Growth1324.Forest.Trace TreeGaps
open Growth1324.Forest.Cuts (rank)
variable {F D : Forest} {b : Bits} {a z n A N : Nat}

theorem pre_eq : Pre = MaskedJoins.Pre := rfl
theorem post_eq : Post = MaskedJoins.Post := rfl
theorem parent_eq : parentRank = MaskedJoins.parentRank := rfl
theorem projected_eq : projected = MaskedJoins.projected := rfl
theorem node_eq : node = MaskedJoins.node := rfl

/-- The contact test reads parents of the actual projected forest. -/
theorem contact (hb : b.length = size F) (num : b.count true = size D) :
    TreeGaps.Legal F D (MaskedJoins.spell b) ↔
      ∀ q l, Post D q l → parentRank (projectX F b) l ≤ q := by
  rw [← MaskedJoins.fits_iff hb num]
  constructor
  · intro h q l p
    obtain ⟨i, hi⟩ := occ_exists ((MaskedJoins.Post.bound p).trans_eq num.symm)
    rw [parent_X hb hi]
    exact h _ _ _ hi p
  · intro h l i q hi p
    exact (parent_X hb hi).symm.trans_le (h q l p)

theorem pre_end (p : Pre F a z) : parentRank F z ≤ a := by
  by_contra! bad
  obtain ⟨k, y, e, h, lt⟩ := parent_spec (by omega : parentRank F z ≠ 0)
  have le := parent_le F z
  by_cases eq : a = k
  · subst k
    have := pre_unique p h
    omega
  obtain ⟨i, j, u, rfl, rfl⟩ := p
  obtain ⟨s, t, v, rfl, rfl⟩ := h
  have is : i < s := lt_of_not_ge fun ge => by
    have := Growth1324.Forest.Cuts.rank_mono (row F) true ge
    omega
  rcases u.noncrossing v is with js | tj
  · have := Growth1324.Forest.Cuts.rank_mono (row F) true js.le
    omega
  · exact lt.not_ge (Growth1324.Forest.Cuts.rank_mono _ _ tj.le)

/-- A retained vertex at n is enclosed by the last retained rank at or before
the original enclosing open a. The hypothesis about A guarantees it exists. -/
theorem cover (hb : b.length = size F) (p : Pre F a z) (lo : a < n) (hi : n < z)
    (ha : rank b true (a+1) = A+1) (hn : Occ b true N n) :
    A < N ∧ ∃ Z, Pre (projectX F b) A Z ∧ N < Z := by
  have en : rank b true n = N := (occ_iff.mp hn).2
  have lt : A < N := by
    have := Growth1324.Forest.Cuts.rank_mono b true (show a+1 ≤ n from lo)
    omega
  have num := (occ_bounds hn).1
  obtain ⟨Z, hZ, _⟩ := pre_exists ((lt.trans num).trans_eq (size_X hb).symm)
  refine ⟨lt, Z, hZ, ?_⟩
  by_contra! le
  obtain ⟨i, j, t, u, v⟩ := hZ
  have step := (Growth1324.Forest.Cuts.interval_count t).1
  have az : A < Z := by omega
  have endZ := pre_end (F := projectX F b) (a := A) (z := Z) ⟨i,j,t,u,v⟩
  obtain ⟨k, hk⟩ := occ_exists (le.trans_lt num)
  have ak : a < k := by
    by_contra! h
    have := (Growth1324.Forest.Cuts.rank_lt_cut hk (j := a+1)).mpr (by omega)
    omega
  have kn : k ≤ n := le_of_not_gt fun h => le.not_gt ((Growth1324.Forest.Cuts.rank_lt_cut hn).mpr h |>.trans_eq
    (show rank b true k = Z from (occ_iff.mp hk).2))
  have r := Growth1324.Forest.Cuts.rank_mono b true (ancestor_le p ak (kn.trans_lt hi))
  rw [parent_X hb hk] at endZ
  omega

end Growth1324.Lower.RoundedParents
