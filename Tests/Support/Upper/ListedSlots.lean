import Growth1324.Upper.Gaps.StopTests

open Function Signed Signed.Gap Signed.Gap.RealGap ScanToken
noncomputable section
namespace GapHistory
variable {S I : Type}

theorem slotIff (M : Machine S I) (s : S) {n : ℕ} (h : Stable M n s) (t : ℕ) (j : I) :
    M.dest (M.up^[t] s) = some j ↔ ∃ a, (min t n,j,a) ∈ marked M n s := by
  induction n generalizing s t with
  | zero =>
    change M.up s = s at h
    rw [iterate_fixed h,marked]
    cases M.dest s <;> simp [slot,eq_comm]
  | succ n ih =>
    rw [marked]
    cases t with
    | zero =>
      rw [iterate_zero_apply]
      cases M.dest s <;> simp [slot,shift,eq_comm]
    | succ t =>
      rw [iterate_succ_apply,ih _ h,Nat.succ_min_succ]
      cases M.dest s <;> simp [slot,shift]

theorem slotBound (M : Machine S I) (s : S) (n : ℕ) (p : ℕ × (I × ℚ))
    (h : p ∈ marked M n s) : p.1 ≤ n := by
  induction n generalizing p s with
  | zero =>
    rw [marked] at h
    cases ht : M.dest s <;> simp [slot,ht] at h
    subst p
    exact le_rfl
  | succ n ih =>
    have a : ∀ x ∈ (marked M n (M.up s)).map (shift (M.q s)), x.1 ≤ n+1 := by
      intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      exact Nat.succ_le_succ (ih _ _ hq)
    rw [marked] at h
    cases ht : M.dest s with
    | none => rw [ht] at h; exact a _ h
    | some j =>
      rw [ht, slot, Option.elim_some] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.zero_le _
      exact a _ h

variable (E : Engine S I) (α δ : ℚ)

/-- Every successful raw history selects exactly one listed occurrence, even
when it has zero weight. No occurrence is assigned to a killed word. -/
theorem matchIff (w : List ℕ) (i j : I) :
    endpoint E w i = some j ↔ ∃ p ∈ items E α δ w.length i,
      p.1 = labels E w ∧ p.2.last = j := by
  induction w generalizing i with
  | nil => simp [endpoint,items,labels]
  | cons t w ih =>
    rw [endpoint,Option.bind_eq_some_iff,List.length_cons,items]
    constructor
    · rintro ⟨x,hx,hj⟩
      obtain ⟨a,ha⟩ := (slotIff E.M _ (E.fixed i) t x).mp hx
      obtain ⟨p,hp,hl,hj⟩ := (ih x).mp hj
      refine ⟨prepend α (min t E.fuel,x,a) p,
        List.mem_flatMap.mpr ⟨_,ha,List.mem_map_of_mem hp⟩,?_,hj⟩
      exact congrArg (List.cons (min t E.fuel)) hl
    · rintro ⟨p,hp,hl,hj⟩
      obtain ⟨⟨l,x,a⟩,he,hm⟩ := List.mem_flatMap.mp hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
      obtain ⟨rfl,eq⟩ := List.cons.inj hl
      exact ⟨x,(slotIff E.M _ (E.fixed i) t x).mpr ⟨a,he⟩,(ih x).mpr ⟨q,hq,eq,hj⟩⟩

theorem uniqueMatch (w : List ℕ) (i j : I) (h : endpoint E w i = some j) :
    ∃! p : Item I, p ∈ items E α δ w.length i ∧ p.1 = labels E w ∧ p.2.last = j := by
  obtain ⟨p,hp,eq,last⟩ := (matchIff E α δ w i j).mp h
  refine ⟨p,⟨hp,eq,last⟩,?_⟩
  rintro q ⟨hq,eq',_⟩
  exact List.inj_on_of_nodup_map (uniqueLabels E α δ w.length i) hq hp (eq'.trans eq.symm)

theorem listedWeight (k : ℕ) (i : I) (p : Item I) (h : p ∈ items E α δ k i) :
    p.2.edges.length = k ∧ p.1.length = k ∧
    p.2.weight = δ * (1-α)^k * (p.2.edges.map Prod.snd).prod := by
  induction k generalizing i p with
  | zero =>
    rw [items,List.mem_singleton] at h
    subst p
    simp
  | succ k ih =>
    rw [items] at h
    obtain ⟨e,_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    obtain ⟨a,c,d⟩ := ih e.2.1 q hq
    simp only [prepend,Gap.extend,List.length_cons,a,c,d,List.map_cons,List.prod_cons,pow_succ,
      true_and]
    ac_rfl

/-- The slot names themselves form a canonical representative of each fiber. -/
theorem representative (k : ℕ) (i : I) (p : Item I) (h : p ∈ items E α δ k i) :
    labels E p.1 = p.1 ∧ endpoint E p.1 i = some p.2.last := by
  induction k generalizing i p with
  | zero =>
    rw [items,List.mem_singleton] at h
    subst p
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [items] at h
    obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    obtain ⟨a,c⟩ := ih e.2.1 q hq
    have l := min_eq_left (slotBound E.M _ _ _ he)
    have t : dest E i e.1 = some e.2.1 := by
      apply (slotIff E.M _ (E.fixed i) e.1 e.2.1).mpr
      rw [l]
      exact ⟨e.2.2,he⟩
    constructor
    · exact congrArg₂ List.cons l a
    · change endpoint E (e.1 :: q.1) i = some q.2.last
      rw [endpoint,t,Option.bind_some,c]

end GapHistory
