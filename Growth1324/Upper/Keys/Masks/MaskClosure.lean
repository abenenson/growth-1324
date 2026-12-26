module
prelude
public import Growth1324.Upper.Keys.Masks.Demand

@[expose] public section
namespace Graph.Binding.Mask

/-- Derive the root address from the same raw rank dictionary used by the edges. -/
def readRoot (d : Tables) (w : Word) : Option Int :=
  match rootKey w with
  | none => if w = [] then some (finish 0) else none
  | some k => (fetchBlock d (rank k)).map fun b => jump b 0

def rootOK (d : Tables) (p : Plan) (w : Word) : Bool :=
  match readRoot d w with
  | none => false
  | some x => need p false x

def seeds (d : Tables) (p : Plan) := codes.all (rootOK d p)

def start (j : Nat) := 4096*j
def count (j : Nat) := min 4096 (392348 - start j)

/-- Both the shard number and the source row are guarded. -/
def part (d : Tables) (p : Plan) (strict : Bool) (j : Nat) :=
  decide (j < 96) && checkRange (blockOK d p strict) 12 (start j) (count j)

def blocksOK (d : Tables) (p : Plan) (strict : Bool) :=
  (List.range 96).all (part d p strict)

def verify (d : Tables) (p : Plan) (strict : Bool) :=
  Binding.check d && seeds d p && blocksOK d p strict

variable {d : Tables} {p : Plan} {strict : Bool} {k : Key} {w : Word}
  {b j a s l : Nat} {r : Fin 8}

theorem root_address (hw : rootKey w = some k) :
    rootOK d p w = true ↔ HasBlock d (rank k) ∧ Used p (Bv d (rank k)) 0 := by
  unfold rootOK readRoot
  simp only [hw]
  constructor
  · intro h
    cases e : fetchBlock d (rank k) with
    | none => rw [e] at h; contradiction
    | some c =>
      obtain ⟨hb,rfl⟩ := block_spec e
      rw [e] at h
      exact ⟨hb,((need_jump (p := p) (q := false) (b := Bv d (rank k)) (by decide : 0 < 8)).mp h).1⟩
  · rintro ⟨⟨hi,hb,lt⟩,hu⟩
    have src : fetchBlock d (rank k) = some (Bv d (rank k)) := by
      simp only [fetchBlock,hi,hb,lt,ite_true]
    rw [src]
    exact (need_jump (p := p) (q := false) (b := Bv d (rank k)) (by decide : 0 < 8)).mpr ⟨hu,by simp⟩

theorem root_member (hw : rootKey w = some k) : w ∈ codes := by
  obtain ⟨v,hv,he⟩ := List.mem_filterMap.mp (root_mem.mpr ⟨w,hw⟩)
  exact root_inj he hw ▸ hv

theorem seeds_iff : seeds d p = true ↔
    ∀ k ∈ roots, HasBlock d (rank k) ∧ Used p (Bv d (rank k)) 0 := by
  constructor
  · intro h t ht
    obtain ⟨v,hv⟩ := root_mem.mp ht
    exact (root_address hv).mp (List.all_eq_true.mp h v (root_member hv))
  · intro h
    apply List.all_eq_true.mpr
    intro v hv
    cases e : rootKey v with
    | none =>
      have := (empty_only hv).mp e
      subst v
      rfl
    | some t => exact (root_address e).mpr (h t (root_mem.mpr ⟨v,e⟩))

theorem roots_used (h : seeds d p = true) (hw : rootKey w = some k) :
    HasBlock d (rank k) ∧ Used p (Bv d (rank k)) 0 ∧
      readRoot d w = some (jump (Bv d (rank k)) 0) := by
  obtain ⟨hb,hu⟩ := seeds_iff.mp h k (root_mem.mpr ⟨w,hw⟩)
  refine ⟨hb,hu,?_⟩
  simp only [readRoot,hw,fetchBlock,hb.1,hb.2.1,hb.2.2,ite_true,Option.map_some]

theorem root_cases (h : seeds d p = true) (hw : w ∈ codes) :
    (w = [] ∧ readRoot d w = some 0) ∨
      ∃ t, rootKey w = some t ∧ Valid t ∧ HasBlock d (rank t) ∧
        Used p (Bv d (rank t)) 0 ∧ readRoot d w = some (jump (Bv d (rank t)) 0) := by
  cases e : rootKey w with
  | none =>
    have := (empty_only hw).mp e
    subst w
    exact .inl ⟨rfl,rfl⟩
  | some t => exact .inr ⟨t,rfl,root_valid e,roots_used h e⟩

theorem part_bounds (hj : j < 96) :
    0 < count j ∧ count j ≤ 2^12 ∧ start j + count j ≤ 392348 := by
  unfold count start
  change 0 < _ ∧ _ ≤ 4096 ∧ _
  omega

theorem part_cover : (j < 96 ∧ start j ≤ b ∧ b < start j + count j) ↔
    b < 392348 ∧ b/4096 = j := by
  unfold count start
  omega

theorem blocks_iff : blocksOK d p strict = true ↔
    ∀ b, b < 392348 → blockOK d p strict b = true := by
  constructor
  · intro h i hi
    obtain ⟨hj,hl,hu⟩ := part_cover.mpr ⟨hi,rfl⟩
    have ok := List.all_eq_true.mp h _ (List.mem_range.mpr hj)
    exact checkRange_sound (Bool.and_eq_true_iff.mp ok).2 i hl hu
  · intro h
    apply List.all_eq_true.mpr
    intro i hi
    have hj := List.mem_range.mp hi
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hj,checkRange_iff.mpr
      ⟨(part_bounds hj).2.1,fun x l u => h x (part_cover.mp ⟨hj,l,u⟩).1⟩⟩

theorem assemble_checks
    (keys : ∀ i, i < 128 → checkRange (keyOK d) 12 (lo i) (len i) = true)
    (starts : seeds d p = true)
    (spans : ∀ i, i < 96 → checkRange (blockOK d p strict) 12 (start i) (count i) = true) :
    verify d p strict = true := by
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨of_shards keys,starts⟩,?_⟩
  apply List.all_eq_true.mpr
  intro i hi
  have lt := List.mem_range.mp hi
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true lt,spans i lt⟩

theorem split_checks (h : verify d p strict = true) :
    Binding.check d = true ∧ seeds d p = true ∧ blocksOK d p strict = true := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨keys,hs⟩ := Bool.and_eq_true_iff.mp left
  exact ⟨keys,hs,right⟩

/-- The source bit at r is deliberately absent. Every slot contributes a demand. -/
theorem mask_closed (h : blocksOK d p strict = true) (hb : b < 392348) (hs : s < 8)
    (e : Tv d b r = some (jump a s)) :
    Required p (p.coarse b) a s ∧ (strict = true → a < b) := by
  exact block_jump (blocks_iff.mp h b hb) hs e

theorem terminal_used (h : blocksOK d p strict = true) (hb : b < 392348)
    (e : Tv d b r = some (finish l)) : Ended p (p.coarse b) l := by
  exact block_finish (blocks_iff.mp h b hb) e

end Graph.Binding.Mask
