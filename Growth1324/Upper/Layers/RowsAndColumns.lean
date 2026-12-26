import Growth1324.Upper.Layers.CommonAnchors

open StanleyWilf
noncomputable section
namespace Walk

variable {n : ℕ} (p : Av n)

/-- Restrict to a rectangle containing the entire image of its position interval. -/
theorem rectangle (a b m k : ℕ) (endPos : a + m ≤ n)
    (box : ∀ i : Fin n, a ≤ i.val → i.val < a + m →
      b ≤ (p.val i).val ∧ (p.val i).val < b + k) :
    m ≤ k ∧ (m = k → ∃ q : Av m, ∀ i : Fin n, a ≤ i.val → i.val < a + m →
      (p.val i).val = b + read ⟨m,q⟩ (i.val - a)) := by
  let atPos (i : Fin m) : Fin n := ⟨a + i.val, by omega⟩
  have valid (i : Fin m) := box (atPos i) (by simp [atPos]) (by simp [atPos])
  let f (i : Fin m) : Fin k := ⟨(p.val (atPos i)).val - b, by have := valid i; omega⟩
  have val (i : Fin m) : (p.val (atPos i)).val = b + (f i).val := by
    have := valid i
    simp only [f]
    omega
  have inj : Function.Injective f := by
    intro i j e
    have h : atPos i = atPos j := p.val.injective (Fin.ext (by rw [val,e,val]))
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  refine ⟨by simpa using Fintype.card_le_of_injective f inj, ?_⟩
  intro eq
  subst k
  let q := Equiv.ofBijective f inj.bijective_of_finite
  have ok : Avoids q := by
    intro i j l r ij jl lr il lj jr
    change f i < f l at il
    change f l < f j at lj
    change f j < f r at jr
    apply p.property (atPos i) (atPos j) (atPos l) (atPos r)
    · exact Nat.add_lt_add_left ij a
    · exact Nat.add_lt_add_left jl a
    · exact Nat.add_lt_add_left lr a
    all_goals rw [Fin.lt_def,val,val]; omega
  refine ⟨⟨q,ok⟩,?_⟩
  intro i lo hi
  let j : Fin m := ⟨i.val-a,by omega⟩
  have e : atPos j = i := Fin.ext (by simp [atPos,j,lo])
  rw [read,dite_eq_left (show i.val-a < m by omega)]
  exact (congrArg (fun x => (p.val x).val) e.symm).trans (val j)

theorem skew_cut (m k : ℕ) (hm : 0 < m) (hn : m < n) (hk : k ≤ n)
    (cut : ∀ i : Fin n, i.val < m ↔ k ≤ (p.val i).val) :
    ¬ Indecomposable ⟨n,p⟩ := by
  intro h
  obtain ⟨u,hu⟩ := rectangle p 0 k m (n-k) (by omega) (by
    intro i _ hi
    have := cut i
    omega)
  obtain ⟨v,hv⟩ := rectangle p m 0 (n-m) k (by omega) (by
    intro i hi _
    have := cut i
    omega)
  obtain ⟨a,ha⟩ := hu (by omega)
  obtain ⟨b,hb⟩ := hv (by omega)
  refine h.2 ⟨⟨m,a⟩,⟨n-m,b⟩,hm,show 0 < n-m by omega, Walk.ext (show n = m + (n-m) by omega) ?_⟩
  intro i hi
  change i < n at hi
  rw [read_pair _ _ _ (show i < m+(n-m) by omega),read,dite_eq_left hi]
  by_cases e : i < m
  · rw [ite_eq_left e]
    simpa only [Nat.sub_zero,show k = n-m by omega] using ha ⟨i,hi⟩ (Nat.zero_le _) (by simpa)
  rw [ite_eq_right e]
  simpa only [Nat.zero_add] using hb ⟨i,hi⟩ (by simpa using e) (by simp; omega)

/-- A proper southeast remainder would force an actual skew factorization. -/
theorem exhaust (h : Indecomposable ⟨n,p⟩) (s : List (Fin n))
    (proper : ∃ i, i ∉ s)
    (sep : ∀ i, i ∉ s → ∀ j ∈ s, i < j ∧ p.val j < p.val i) : s = [] := by
  by_contra ne
  obtain ⟨a,ha⟩ := proper
  have ns : s.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil s ne
    exact ⟨x,List.mem_toFinset.mpr hx⟩
  obtain ⟨b,hb,low⟩ := s.toFinset.exists_min_image id ns
  obtain ⟨c,hc,high⟩ := s.toFinset.exists_max_image p.val ns
  simp only [List.mem_toFinset,id_eq] at hb hc low high
  have ab := (sep a ha b hb).1
  apply skew_cut p b.val ((p.val c).val+1) (by omega) b.isLt (by omega) _ h
  intro i
  by_cases e : i ∈ s
  · have := low i e
    have := high i e
    omega
  have := (sep i e b hb).1
  have := (sep i e c hc).2
  omega

end Walk
