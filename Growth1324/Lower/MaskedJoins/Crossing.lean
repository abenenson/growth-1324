module

public import Growth1324.Lower.MaskedJoins.Forest

@[expose] public section

/-! At a Y close, each X ancestor of the next open must have opened
before any close in this Y subtree. All vertex indices here start at zero. -/
namespace Growth1324.Lower.MaskedJoins
open Growth1324.Forest.Trace TreeGaps
open Growth1324.Forest.Cuts (rank rank_lt_cut rank_mono rank_step)

/-- Preorder interval [a,z) of a matched pair. -/
def Pre (F : Forest) (a z : Nat) : Prop :=
  ∃ i j, Pair (row F) i j ∧ rank (row F) true i = a ∧ rank (row F) true j = z

/-- Postorder interval [q,l] of a matched pair. -/
def Post (G : Forest) (q l : Nat) : Prop :=
  ∃ i j, Pair (row G) i j ∧ rank (row G) false i = q ∧ rank (row G) false j = l

def Guard (F G : Forest) (s : Bits) : Prop :=
  ∀ q l t, Post G q l → Occ s false l t →
    ∀ a z i, Pre F a z → Occ s true a i →
      a < rank s true t → rank s true t < z → rank s false i ≤ q

variable {F G : Forest} {s : Bits} {a z q l i j t : Nat}

theorem rank_bound (s : Bits) (b : Bool) (i : Nat) : rank s b i ≤ s.count b := by
  have h := congrArg (List.count b) (List.take_append_drop i s)
  rw [List.count_append] at h
  exact Nat.le.intro h

theorem Pre.bound (p : Pre F a z) : z ≤ size F := by
  obtain ⟨_, j, _, _, rfl⟩ := p
  rw [← row_count F true]
  exact rank_bound _ _ j

theorem Post.bound (p : Post G q l) : l < size G := by
  obtain ⟨i, j, h, _, rfl⟩ := p
  rw [← row_count G false]
  have b := rank_bound (row G) false (j+1)
  rw [rank_step h.ends.2.1] at b
  exact b

theorem earlier {b : Bool} (h : s[i]? = some b) (lt : i < j) :
    rank s b i < rank s b j :=
  (rank_lt_cut (occ_iff.mpr ⟨h, rfl⟩)).mpr lt

theorem legal_guard (h : Legal F G s) : Guard F G s := by
  intro q l t post yt a z i pre xi lo hi
  obtain ⟨u, v, px, rfl, rfl⟩ := pre
  obtain ⟨r, d, py, rfl, rfl⟩ := post
  have it := (rank_lt_cut xi).mp lo
  by_contra! bad
  have join := join_iff.mpr h.1
  have b := Pre.bound (F := F) ⟨u, v, px, rfl, rfl⟩
  have c := Post.bound (G := G) ⟨r, d, py, rfl, rfl⟩
  have id' : rank s false i ≤ rank (row G) false d := by
    rw [← (occ_iff.mp yt).2]
    exact rank_mono _ _ it.le
  obtain ⟨t', xt⟩ := occ_exists (hi.trans_le (b.trans_eq join.1.symm))
  obtain ⟨u', xu⟩ := occ_exists (hi.trans_le (b.trans_eq (row_count F true).symm))
  obtain ⟨v', mx, lx, hx⟩ := Growth1324.Forest.Cuts.inside px xu (by rw [rank_step px.ends.1]; exact lo) hi
  have tt : t < t' := by
    have le := not_lt.mp (mt (rank_lt_cut (j := t) xt).mpr (lt_irrefl _))
    exact lt_of_le_of_ne le fun e => by
      subst t'
      have := (occ_iff.mp xt).1
      rw [(occ_iff.mp yt).1] at this
      contradiction
  obtain ⟨i', yi⟩ := occ_exists
    (bad.trans_le (rank_bound s false i))
  obtain ⟨d', yd⟩ := occ_exists
    ((bad.trans_le id').trans_le (c.le.trans_eq (row_count G false).symm))
  have low : rank (row G) false (r+1) ≤ rank (row G) false r := by
    have e := (Growth1324.Forest.Cuts.interval_count py).2
    unfold rank at *
    rw [← Growth1324.Forest.Cuts.rank_interval py, List.count_append] at e
    omega
  obtain ⟨r', my, ly, hy⟩ := Growth1324.Forest.Cuts.inside py yd low (bad.trans_le id')
  apply h.2
  exact ⟨i, t, u, d, it, ⟨_, xi, occ_iff.mpr ⟨px.ends.1, rfl⟩⟩,
    ⟨_, yt, occ_iff.mpr ⟨py.ends.2.1, rfl⟩⟩,
    ⟨t', u', v, v', tt, ⟨_, xt, xu⟩, px, mx, by omega, by omega⟩,
    ⟨i', d', r, r', (rank_lt_cut yi).mp bad, ⟨_, yi, yd⟩, py, my, by omega, by omega⟩⟩

theorem guard_legal (h : Join F G s) (g : Guard F G s) : Legal F G s := by
  refine ⟨join_iff.mp h, ?_⟩
  rintro ⟨i, t, u, d, it, ⟨a, xi, xu⟩, ⟨l, yt, yd⟩,
    ⟨t', u', v, v', tt, ⟨b, xt, xu'⟩, px, px', _, vv⟩,
    i', d', r, r', ii, ⟨c, yi, yd'⟩, py, py', rr, _⟩
  change Occ s true a i at xi
  change Occ s false l t at yt
  change Occ s true b t' at xt
  change Occ s false c i' at yi
  change Pair (row F) u v at px
  change Pair (row G) r d at py
  have bl : rank s true t ≤ b := by
    rw [← (occ_iff.mp xt).2]
    exact rank_mono _ _ tt.le
  have cl : rank (row G) false r ≤ c := by
    rw [← (occ_iff.mp yd').2]
    exact rank_mono _ _ (rr.trans py'.lt).le
  have ub : b < rank (row F) true v := (rank_lt_cut xu').mpr (px'.lt.trans vv)
  exact (g _ l t ⟨r, d, py, rfl, (occ_iff.mp yd).2⟩ yt a _ i
    ⟨u, v, px, (occ_iff.mp xu).2, rfl⟩ xi ((rank_lt_cut xi).mpr it)
    (bl.trans_lt ub)).not_gt (cl.trans_lt ((rank_lt_cut yi).mpr ii))

end Growth1324.Lower.MaskedJoins
