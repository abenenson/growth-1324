import Growth1324.Upper.Survival.AllOutputs

open StanleyWilf Placement Frames Contour Sites
namespace RootCut

def vertices (f : Forest) := f.path.count true
def key (f : Forest) := Ledger.code f.path

theorem countNode (c d : Forest) :
    vertices (.node c d) = vertices c + vertices d + 1 := by
  simp [vertices,Forest.path]

theorem countJoin (p f : Forest) :
    vertices (p.join f) = vertices p + vertices f := by simp [vertices]

theorem locate (f : Forest) (k : ℕ) (lo : 0 < k) (hi : k ≤ vertices f) :
    ∃ p c d : Forest, f = p.join (.node c d) ∧
      vertices p < k ∧ k ≤ vertices p + 1 + vertices c := by
  induction f generalizing k with
  | nil => exact False.elim (Nat.not_lt_of_ge hi lo)
  | node c d _ ih =>
    rw [countNode] at hi
    by_cases h : k ≤ 1 + vertices c
    · exact ⟨.nil,c,d,rfl,lo,h⟩
    obtain ⟨p,x,y,e,a,t⟩ := ih (k - (vertices c + 1)) (by omega) (by omega)
    refine ⟨.node c p,x,y,?_,?_,?_⟩
    · rw [Forest.join,← e]
    · rw [countNode]; omega
    rw [countNode]; omega

theorem initial (w : Word) : Ledger.code w <+: w := by
  by_cases h : size w < 10
  · rw [Ledger.short h]
  obtain ⟨p,t,_,r,s⟩ := Ledger.firstTen w (by omega)
  rw [s,r]
  exact ⟨t,by simp⟩

theorem inside {a d u : Word} (h : u <+: a ++ d) (last : Ends u)
    (le : size u ≤ size a) : u <+: a := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append a d) with v | ⟨w,rfl⟩
  · exact v
  cases w using List.reverseRecOn with
  | nil => simp
  | append_singleton w t =>
    rw [← List.append_assoc] at last le ⊢
    have eq := last.resolve_left (by simp)
    rw [List.getLast?_concat] at eq
    cases Option.some.inj eq
    simp [size] at le
/-- For a forest with at least ten vertices, split the key into the preceding forest path, a root opening and a prefix of the child key with fewer than ten opens. -/
theorem long (f : Forest) (h : 10 ≤ vertices f) :
    ∃ (p c d : Forest) (u : Word), f = p.join (.node c d) ∧
      key f = p.path ++ true::u ∧ u <+: key c ∧ Ends u ∧ size u < 10 := by
  obtain ⟨p,c,d,rfl,lo,hi⟩ := locate f 10 (by decide) h
  let w := (p.join (.node c d)).path
  have de : w = p.path ++ true :: (c.path ++ false :: d.path) := by
    unfold w
    rw [Forest.path_join,Forest.path]
  have pre := initial w
  have sz : size (Ledger.code w) = 10 := (Ledger.sizeCode w).trans (min_eq_right h)
  obtain ⟨t,_,_,_,last⟩ := Ledger.firstTen w h
  conv at pre => rhs; rw [de]
  have pr : p.path <+: Ledger.code w := by
    rcases List.prefix_or_prefix_of_prefix pre (List.prefix_append _ _) with q | q
    · have v : size (Ledger.code w) ≤ vertices p := q.count_le true
      omega
    exact q
  obtain ⟨l,eq⟩ := pr
  rw [← eq,List.prefix_append_right_inj] at pre
  cases l with
  | nil =>
    rw [← eq,List.append_nil] at sz
    exact False.elim (lo.ne sz)
  | cons t' u =>
    obtain ⟨et,q⟩ := List.cons_prefix_cons.mp pre
    subst t'
    have len : vertices p + (size u + 1) = 10 := by
      rw [← eq] at sz
      simpa only [vertices,size,List.count_append,List.count_cons_self] using sz
    have en : Ends u := by
      cases u using List.reverseRecOn with
      | nil => exact Or.inl rfl
      | append_singleton v b =>
        have y := congrArg List.getLast? (eq.trans last)
        rw [← List.cons_append,← List.append_assoc] at y
        simp only [List.getLast?_concat] at y
        exact Or.inr (by rw [List.getLast?_concat,y])
    have a : u <+: c.path := inside q en (by change size u ≤ vertices c; omega)
    refine ⟨p,c,d,u,rfl,eq.symm,?_,en,by omega⟩
    by_cases sm : size c.path < 10
    · rw [key,Ledger.short sm]
      exact a
    obtain ⟨z,r⟩ := initial c.path
    apply inside (d := z) (by rw [key,r]; exact a) en
    rw [key,Ledger.sizeCode]
    omega

theorem depth {u : Word} (h : Valid [] u) : ∃ n, Depth u n := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨0,.base Frames.nil⟩
  | append_singleton u b ih =>
    obtain ⟨a,t⟩ := (validAppend _ _ _).mp h
    obtain ⟨n,p⟩ := ih a
    cases b with
    | true => exact ⟨_,.up p Frames.nil⟩
    | false =>
      cases n with
      | zero =>
        have e := (Frames.actual p []).1
        exact False.elim (t.1 (List.length_eq_zero_iff.mp e))
      | succ n => exact ⟨n,popOne p⟩

theorem oldest (p c : Forest) {u : Word} (h : u <+: key c) :
    (readWord [] (p.path ++ true::u)).getLast? = some u := by
  obtain ⟨w,r⟩ := h.trans (initial c.path)
  have v := valid (balanced c) []
  rw [← r,validAppend] at v
  obtain ⟨_,a⟩ := depth v.1
  rw [appendWord,readComplete (balanced p)]
  change (readWord [[]] u).getLast? = _
  rw [(Frames.actual a [[]]).2]
  simp [ForestScan.extendAll]

theorem unique {p c q d : Forest} {u v : Word}
    (h : u <+: key c) (k : v <+: key d) (same : p.path ++ true::u = q.path ++ true::v) :
    p = q ∧ u = v := by
  have a := oldest p c h
  rw [same,oldest q d k] at a
  cases Option.some.inj a
  have b := congrArg Forest.parse (List.append_cancel_right same)
  exact ⟨by simpa using b,rfl⟩

end RootCut
