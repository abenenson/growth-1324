module

public import Growth1324.Lower.Finite.Labels.LabelTree

/-! # Controls for the menu, its pages and its tree

Each control damages one thing and shows that it is refused: by the test over the pointers, by the shape of the
tree, by the cover or by the pages. Four of them hold for every damage of their kind: a wrong last entry, a wrong
gap pointer, a wrong parent, and any other column of prefixes (`kid_only`). -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Damaged
open Forest Checker Checker.Direct Checker.Direct.Cuts Eight.Trajectory

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

/-- One value replaced. -/
def put (f : ℕ → ℕ) (at' new i : ℕ) : ℕ := bif Nat.beq i at' then new else f i

/-! ## Wrong gaps and wrong last entries -/

/-- **A node with any other last entry is refused**, wherever it stands in the tree. -/
theorem entry_refused {i a : ℕ} (hi : i < 60000) (l : kid i ≤ a) (r : a < kid (i+1)) {e : Context.Entry}
    (ne : e ≠ last a) (own : Bool) (below next : Grove) :
    (Grove.node own (label a) e below next).grows (label i) = false := by
  have no : ¬Context.trace (label a) = Context.trace (label i)++[e] := fun h ↦
    ne (List.singleton_injective (List.append_inj' (h.symm.trans (kid_trace hi l r)) rfl).2)
  rw [Grove.grows,decide_eq_false no,Bool.false_and,Bool.false_and]

theorem gapF_lt (n : ℕ) {a : ℕ} (pos : 0 < a) (ha : a < 60000) : gapF n a < a := by
  induction n generalizing a with
  | zero => exact pos
  | succ n ih =>
    obtain ⟨p,k⟩ := parts_lt pos ha
    rw [gapF,force_eq,Bool.cond_eq_ite]
    split
    · exact p
    rename_i h
    have nz : 0 < pointer 1 a := Nat.pos_of_ne_zero fun e ↦ h (Nat.beq_eq.mpr e)
    exact (ih nz (k.trans ha)).trans k

/-- **A gap pointer to a wrong label is refused**, for every wrong place. -/
theorem gap_refused {i a j : ℕ} (hi : i < 60000) (l : kid i ≤ a) (r : a < kid (i+1)) (hj : j < 60000)
    (ne : j ≠ gapPlace a) (own : Bool) (below next : Grove) :
    (Grove.node own (label a) ((last a).1,label j) below next).grows (label i) = false := by
  refine entry_refused hi l r (fun e ↦ ne ?_) own below next
  have ha := r.trans_le (kid_top hi)
  have small : gapPlace a < a := gapF_lt 18 ((kid_pos hi.le).trans_le l) ha
  exact label_apart j hj _ (small.trans ha) (congrArg Prod.snd e)

/-- A flipped root flag is refused too. -/
theorem flag_refused {i a : ℕ} (hi : i < 60000) (l : kid i ≤ a) (r : a < kid (i+1)) (own : Bool)
    (below next : Grove) :
    (Grove.node own (label a) (!(last a).1,(last a).2) below next).grows (label i) = false :=
  entry_refused hi l r (fun e ↦ Bool.not_ne_self _ (congrArg Prod.fst e)) own below next

/-! ## Wrong parents -/

/-- Labels with the same trace stand at the same place. -/
theorem trace_apart {i j : ℕ} (hi : i < 60000) (hj : j < 60000)
    (e : Context.trace (label i) = Context.trace (label j)) : i = j := by
  have g : Context.gaps (label i) = Context.gaps (label j) := congrArg (List.map Prod.snd) e
  have n : nodes (label i) = nodes (label j) := by rw [← Context.gap_length,g,Context.gap_length]
  have w : widths (label i) = widths (label j) := by
    simp only [widths,List.map_drop,List.map_append,List.map_singleton,g,n]
  have k : key i = key j :=
    Option.some.inj ((labelAt_key names_up hi).symm.trans ((congrArg codeKey w).trans (labelAt_key names_up hj)))
  rcases lt_trichotomy i j with h|h|h
  · exact absurd k (PickTable.mono (t := names) names_up h hj).ne
  · exact h
  exact absurd k.symm (PickTable.mono (t := names) names_up h hi).ne

/-- **A node under any wrong parent is refused**, whatever its last entry says. -/
theorem parent_refused {i j a : ℕ} (hi : i < 60000) (hj : j < 60000) (l : kid i ≤ a) (r : a < kid (i+1))
    (ne : j ≠ i) (e : Context.Entry) (own : Bool) (below next : Grove) :
    (Grove.node own (label a) e below next).grows (label j) = false := by
  have no : ¬Context.trace (label a) = Context.trace (label j)++[e] := fun h ↦
    ne (trace_apart hj hi (List.append_inj' (h.symm.trans (kid_trace hi l r)) rfl).1)
  rw [Grove.grows,decide_eq_false no,Bool.false_and,Bool.false_and]

/-- **There is only one column.** Any numbers with the right two ends that pass the test are those of `kid`, so
every damaged column is refused by the test or by an end. -/
theorem kid_only {first : ℕ → ℕ} (start : first 0 = 1) (stop : first 60000 = 60000)
    (all : Places (Kin first) 0 60000) : ∀ i ≤ 60000, first i = kid i := by
  have same {a i j : ℕ} (hi : i < 60000) (hj : j < 60000) (l : first i ≤ a) (r : a < first (i+1))
      (l' : kid j ≤ a) (r' : a < kid (j+1)) : i = j := by
    have ha := r'.trans_le (kid_top hj)
    have pos := (kid_pos hj.le).trans_le l'
    have t := (prefix_trace all pos ha hi l r (label_nodes ha)).symm.trans (kid_trace hj l' r')
    exact trace_apart hi hj (List.append_inj' t rfl).1
  have mono {i j : ℕ} (ij : i ≤ j) (hj : j ≤ 60000) : first i ≤ first j := by
    induction j with
    | zero => rw [Nat.le_zero.mp ij]
    | succ j ih =>
      rcases ij.eq_or_lt with rfl|lt
      · exact le_rfl
      exact (ih (Nat.lt_succ_iff.mp lt) (by omega)).trans (all j (Nat.zero_le _) hj).1
  intro i hi
  induction i with
  | zero => rw [start,kid_first]
  | succ i ih =>
    have e := ih (by omega)
    have up := (all i (Nat.zero_le _) hi).1
    have up' := (kin_all i (Nat.zero_le _) hi).1
    have top := kid_top hi
    have end' := mono hi le_rfl
    have one := kid_pos (show i ≤ 60000 by omega)
    rcases lt_trichotomy (first (i+1)) (kid (i+1)) with h|h|h
    · obtain ⟨j,hj,l,r⟩ := between (cut := first) (i := first (i+1)) (n := 60000) (by omega) (by omega)
      have s := same hj hi l r (by omega) h
      subst s
      exact absurd r (lt_irrefl _)
    · exact h
    obtain ⟨j,hj,l,r⟩ := kid_of (a := kid (i+1)) (by omega) (by omega)
    have s := same hi hj (by omega) h l r
    subst s
    exact absurd r (lt_irrefl _)

/-- Changing any one interior entry of the column violates `Places`. -/
theorem kid_refused {i x : ℕ} (pos : 0 < i) (hi : i < 60000) (ne : x ≠ kid i) :
    ¬Places (Kin (put kid i x)) 0 60000 := fun all ↦ ne (by
  have p {j : ℕ} (h : j ≠ i) : put kid i x j = kid j := by
    rw [put,show Nat.beq j i = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.beq_eq.mp e),Bool.cond_false]
  have h := kid_only ((p pos.ne).trans kid_first) ((p hi.ne').trans kid_last) all i hi.le
  rwa [put,show Nat.beq i i = true from Nat.beq_eq.mpr rfl,Bool.cond_true] at h)

/-- The evaluated test on the first eight prefixes: the real column, one number too high, one too low, and a
suffix that reads as zero from index 4 onward. -/
theorem steps_refused : kinOk kid 8 0 = true ∧ kinOk (put kid 5 (kid 5+1)) 8 0 = false ∧
    kinOk (put kid 5 (kid 5-1)) 8 0 = false ∧ kinOk (fun i ↦ bif Nat.blt 3 i then 0 else kid i) 8 0 = false := by
  decide +kernel

/--
error: Tactic `decide` proved that the proposition
  kinOk (put kid 5 (kid 5 + 1)) 8 0 = true
is false
-/
#guard_msgs in
example : kinOk (put kid 5 (kid 5+1)) 8 0 = true := by decide +kernel

/-! ## A label that is not in the tree -/

/-- The column without its last label. -/
noncomputable def short (i : ℕ) : ℕ := bif Nat.blt 59999 (kid i) then 59999 else kid i

/-- The last 2656 steps accept the shorter column, whose endpoint is 59999 instead of 60000. -/
theorem short_refused : kinOk short 2656 57344 = true ∧ short 60000 = 59999 ∧ kid 60000 = 60000 := by
  decide +kernel

/-- **A missing label is refused by `cover`.** The tree without its lowest level has the right shape, but the last
label is not in it. -/
theorem cover_refused : (under 17 0).grows .nil = true ∧
    ¬∀ p ∈ menu.labels, p ≠ .nil → p ∈ (under 17 0).labels := by
  refine ⟨under_grows 17 (i := 0) (by decide),fun h ↦ ?_⟩
  have m := h (label 59999) (label_mem (by decide)) fun e ↦ by
    have := (label_nil (i := 59999) (by decide)).mp e
    omega
  obtain ⟨_,_,_,_,_,small⟩ := under_mem (i := 0) (by decide) m
  rw [last_nodes,label_zero,nodes] at small
  omega

/-! ## Wrong pages -/

/-- Two pages that share the place 100. -/
def lap : ℕ → Finset Forest
  | 0 => labelsIn 1 101
  | _ => labelsIn 100 60000

/-- **Pages with a common place are refused**, although they cover all labels. -/
theorem lap_refused : menu.labels.erase .nil = (Finset.range 2).biUnion lap ∧
    ¬Pages (menu.labels.erase .nil) (Finset.range 2) lap := by
  constructor
  · rw [menu_erase]
    ext f
    simp only [Finset.mem_biUnion,Finset.mem_range]
    constructor
    · intro h
      obtain ⟨i,l,r,rfl⟩ := mem_in.mp h
      rcases lt_or_ge i 101 with c|c
      · exact ⟨0,by decide,mem_in.mpr ⟨i,l,c,rfl⟩⟩
      exact ⟨1,by decide,mem_in.mpr ⟨i,by omega,r,rfl⟩⟩
    · rintro ⟨k,_,h⟩
      cases k with
      | zero =>
        obtain ⟨i,l,r,rfl⟩ := mem_in.mp h
        exact mem_in.mpr ⟨i,l,by omega,rfl⟩
      | succ k =>
        obtain ⟨i,l,r,rfl⟩ := mem_in.mp h
        exact mem_in.mpr ⟨i,by omega,r,rfl⟩
  · intro h
    have d := h.apart (Finset.mem_coe.mpr (Finset.mem_range.mpr (show 0 < 2 by decide)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (show 1 < 2 by decide))) (by decide)
    exact Finset.disjoint_left.mp d (mem_in.mpr ⟨100,by decide,by decide,rfl⟩)
      (mem_in.mpr ⟨100,by decide,by decide,rfl⟩)

/-- **A page list that ends one place early is refused**, however it is cut. -/
theorem early_refused {cut : ℕ → ℕ} {n : ℕ} (early : ∀ k ≤ n, cut k ≤ 59999) :
    ¬Pages (menu.labels.erase .nil) (Finset.range n) fun k ↦ labelsIn (cut k) (cut (k+1)) := by
  intro h
  have m : label 59999 ∈ menu.labels.erase .nil := by
    rw [menu_erase]
    exact mem_in.mpr ⟨59999,by decide,by decide,rfl⟩
  rw [h.cover] at m
  obtain ⟨k,hk,m⟩ := Finset.mem_biUnion.mp m
  obtain ⟨i,_,r,e⟩ := mem_in.mp m
  have b := early (k+1) (Finset.mem_range.mp hk)
  have := label_apart i (by omega) 59999 (by decide) e
  omega

/-! ## Too many vertices -/

/-- **No forest with 19 vertices is in the menu.** -/
theorem tall_refused {f : Forest} (h : nodes f = 19) : f ∉ menu.labels := fun m ↦ by
  have := menu_nodes f m
  omega

/-- Keys of the list whose last label has one more vertex, below its last root. -/
def tall : ℕ → ℕ := keyAt (pointer 0) (put (pointer 1) 59999 1)

/-- **The test of the last size is needed.** The order of the keys accepts this longer label. Its size is refused. -/
theorem size_refused : climb tall 1 59998 = true ∧ Nat.ble ((tall 59999).log2/5) 18 = false ∧
    Nat.ble ((key 59999).log2/5) 18 = true := by decide +kernel

/--
error: Tactic `decide` proved that the proposition
  ((tall 59999).log2 / 5).ble 18 = true
is false
-/
#guard_msgs in
example : Nat.ble ((tall 59999).log2/5) 18 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Real.Damaged
