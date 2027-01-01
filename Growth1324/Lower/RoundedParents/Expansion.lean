module

public import Growth1324.Lower.RoundedParents.Events

@[expose] public section

/-! A violation of the true guard yields a violation of the compressed guard.
The two strict interval witnesses are transported independently. -/
namespace Growth1324.Lower.RoundedParents
open Growth1324.Forest.Trace TreeGaps BlockRenewal
open Growth1324.Forest.Cuts (rank)
variable {F G : Forest} {d : Runs} {i t a z q l : ℕ}

theorem open_interval (len : width (side true d) = size F)
    (p : Pre F a z) (lo : a < rank (expand d) true t) (hi : rank (expand d) true t < z)
    {u v w r : List ℕ} {j k : ℕ} (e : side true d = u ++ k :: v)
    (ea : a = width u + j) (le : j ≤ k) (f : side true d = w ++ r)
    (en : rank (expand d) true t = width w) :
    u.length < w.length ∧ ∃ Z, Pre (projectX F (heads (side true d))) u.length Z ∧
      w.length < Z := by
  have num := MaskedJoins.Pre.bound p
  apply cover ((heads_length _).trans len) p lo hi
  · rw [e, ea]
    exact through_run _ _ le
  · rw [f, en]
    apply next_run
    rw [← f, len, ← en]
    exact hi.trans_le num

theorem close_interval (len : width (side false d) = size G)
    (p : Post G q l) (lo : q < rank (expand d) false i)
    (hi : rank (expand d) false i ≤ l)
    {u v w r : List ℕ} {j k : ℕ} (e : side false d = u ++ k :: v)
    (el : l = width u + j) (le : j ≤ k) (f : side false d = w ++ r)
    (en : rank (expand d) false i = width w) :
    w.length ≤ u.length ∧ ∃ Q, Post (projectY G (lasts (side false d))) Q u.length ∧
      Q < w.length := by
  have bound := MaskedJoins.Post.bound p
  have len' : (heads (side false d).reverse).length = size (reflect G) := by
    rw [heads_length, width_rev, len, size_reflect]
  have hl : u.length < (side false d).length := by rw [e]; simp
  have hw : w.length ≤ (side false d).length := by rw [f]; simp
  have a' : rank (heads (side false d).reverse) true (size G - (l+1) + 1) =
      (side false d).length - (u.length+1) + 1 := by
    rw [← len, e, el]
    exact through_last _ _ le
  have n' : Occ (heads (side false d).reverse) true ((side false d).length - w.length)
      (size G - width w) := by
    rw [← len, f]
    exact cut_last (by omega)
  obtain ⟨lt, Z, pZ, hz⟩ := cover len' (post_reflect p)
    (n := size G - width w) (by omega) (by omega) a' n'
  have h := pre_reflect pZ
  have boundZ := MaskedJoins.Pre.bound pZ
  rw [size_X len', heads_count, List.length_reverse] at boundZ
  rw [size_X len', heads_count, List.length_reverse,
    show (side false d).length - ((side false d).length - (u.length+1) + 1) =
      u.length by omega] at h
  rw [projectY, lasts, List.reverse_reverse]
  exact ⟨by omega, _, h, by omega⟩

/-- The two outer events lie in ordered compressed runs. The strict bounds
on the opposite cuts force earlier Y and later X runs as well. -/
theorem expand_legal (join : Join F G (expand d))
    (ok : Legal (projectX F (heads (side true d))) (projectY G (lasts (side false d)))
      (bits d)) : Legal F G (expand d) := by
  apply MaskedJoins.guard_legal join
  intro q l t post yt a z i pre xi lo hi
  by_contra! bad
  have it := (Growth1324.Forest.Cuts.rank_lt_cut xi).mp lo
  have yl : rank (expand d) false i ≤ l :=
    (Growth1324.Forest.Cuts.rank_mono _ _ it.le).trans_eq (occ_iff.mp yt).2
  obtain ⟨I,u,v,w,r,k,j,X,e,ea,le,f,en,m⟩ := event xi
  obtain ⟨T,U,V,W,R,K,J,Y,E,el,LE,H,EN,M⟩ := event yt
  simp only [Bool.not_true] at f en m
  simp only [Bool.not_false] at H EN M
  obtain ⟨low,Z,P,high⟩ := open_interval ((expand_count d true).symm.trans join.1)
    pre lo hi e ea le H EN
  obtain ⟨_,Q,S,less⟩ := close_interval ((expand_count d false).symm.trans join.2)
    post bad yl E el LE f en
  have guard := MaskedJoins.legal_guard ok _ _ _ S Y _ _ _ P X
    (by rwa [M]) (by rwa [M])
  rw [m] at guard
  exact less.not_ge guard

end Growth1324.Lower.RoundedParents
