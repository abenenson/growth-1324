module

public import Growth1324.Lower.BlockRenewal.Library

@[expose] public section

/-! Physical and projected joins. Tree boundaries measure the normalized
weight. The finer data of a fixed split of the lower row determines which
of these boundaries are available for renewal. -/
namespace Growth1324.Lower.BlockRenewal
open Growth1324.Forest.Trace TreeGaps DecoratedStacks
noncomputable section
variable {D : Library}

def glue (y : List (Block D)) : Forest := y.flatMap Subtype.val
def shapes (y : List (Index D)) : List D.shape := y.flatMap Subtype.val
def lower (y : List (Reading D false)) : List Selection := y.flatMap Reading.marks
def dest (y : List (Reading D false)) := y.map Reading.block
def view (y : List (Reading D false)) := y.map Reading.index

theorem lower_trees (y : List (Reading D false)) :
    (lower y).map Selection.tree = glue (dest y) := by
  induction y with
  | nil => rfl
  | cons a y ih =>
    change (a.marks ++ lower y).map _ = a.block.val ++ glue (dest y)
    rw [List.map_append, a.trees, ih]

theorem lower_stats (y : List (Reading D false)) :
    (lower y).map (D.stat false) = shapes (view y) := by
  induction y with
  | nil => rfl
  | cons a y ih =>
    change (a.marks ++ lower y).map _ = a.index.val ++ shapes (view y)
    rw [List.map_append, a.stats, ih]

theorem lower_unique {y z : List (Reading D false)} (d : dest y = dest z)
    (m : lower y = lower z) : y = z := by
  induction y generalizing z with
  | nil => simpa [dest] using d.symm
  | cons a y ih =>
    cases z with
    | nil => simp [dest] at d
    | cons b z =>
      have ⟨e,f⟩ := List.cons.inj d
      change a.marks ++ lower y = b.marks ++ lower z at m
      have len : a.marks.length = b.marks.length := by
        rw [← List.length_map (f := Selection.tree), a.trees, show a.block = b.block from e,
          ← b.trees, List.length_map]
      obtain ⟨i,j⟩ := List.append_inj m len
      rw [Reading.unique i, ih f j]

def ends (x y : ℕ → Prop) : Ends := fun b => if b then x else y
def treeEnds (D : Library) (x y : List D.shape) :=
  ends (AtEnd D.order x) (AtEnd D.order y)
def blockEnds (x : Index D) (y : List (Index D)) :=
  ends (AtEnd D.order x.val) (AtEnd (fun i : Index D => vertices D i.val) y)
def physical (x y : Forest) := ends (Boundary x) (Boundary y)
def fixed (x : Forest) (y : List (Block D)) :=
  ends (Boundary x) (AtEnd (fun i : Block D => size i.val) y)

theorem at_map {A C : Type} (f : A → C) (g : C → ℕ) (l : List A) :
    AtEnd g (l.map f) = AtEnd (g ∘ f) l := by
  funext i
  apply propext
  constructor
  · rintro ⟨p,h,e⟩
    refine ⟨l.take p.length, List.take_prefix _ _, ?_⟩
    have le := h.length_le
    rw [List.length_map] at le
    have pre : (l.take p.length).map f <+: l.map f :=
      ⟨(l.drop p.length).map f, by rw [← List.map_append, List.take_append_drop]⟩
    rw [e, ← List.map_map, prefix_length_eq pre h (by simp [le])]
  · rintro ⟨p,⟨t,rfl⟩,e⟩
    exact ⟨p.map f, ⟨t.map f, (List.map_append).symm⟩, by rw [List.map_map, e]⟩

theorem at_tree (x : Forest) : Boundary x = AtEnd half x := by
  funext i
  apply propext
  constructor
  · rintro ⟨p,t,rfl,e⟩
    exact ⟨p, List.prefix_append _ _, e⟩
  · rintro ⟨p,⟨t,rfl⟩,e⟩
    exact ⟨p,t,rfl,e⟩

theorem small_trees (l : List Selection) (D : Library) (b : Bool) :
    AtEnd D.order (l.map (D.stat b)) = small (l.map Selection.runs) := by
  rw [small, at_map, at_map, show D.order ∘ D.stat b = List.length ∘ Selection.runs
    from funext (D.ranks b)]

theorem large_trees (l : List Selection) :
    Boundary (l.map Selection.tree) = large (l.map Selection.runs) := by
  rw [at_tree, large, at_map, at_map, show half ∘ Selection.tree = width ∘ Selection.runs
    from funext fun s => s.full.symm]

theorem tree_track {d : Runs} {l k : List Selection}
    (a : side true d = runsOf l) (c : side false d = runsOf k) (D : Library) :
    Track d (treeEnds D (l.map (D.stat true)) (k.map (D.stat false)))
      (physical (l.map Selection.tree) (k.map Selection.tree)) := by
  apply track_groups (fun b => if b then l.map Selection.runs else k.map Selection.runs)
  · intro b
    cases b
    · simpa [runsOf, List.flatMap_def] using c
    · simpa [runsOf, List.flatMap_def] using a
  · intro b
    cases b <;> exact small_trees _ _ _
  · intro b
    cases b <;> exact large_trees _

theorem block_track {d : Runs} {x : Reading D true} {y : List (Reading D false)}
    (a : side true d = runsOf x.marks) (c : side false d = runsOf (lower y)) :
    Track d (blockEnds x.index (view y)) (fixed x.block.val (dest y)) := by
  let g := fun r : Reading D false => runsOf r.marks
  apply track_groups (fun b => if b then x.marks.map Selection.runs else y.map g)
  · intro b
    cases b with
    | true => simpa [runsOf, List.flatMap_def] using a
    | false =>
      rw [c]
      change runsOf (lower y) = (y.map g).flatten
      clear c
      induction y with
      | nil => rfl
      | cons r y ih =>
        change runsOf (r.marks ++ lower y) = g r ++ (y.map g).flatten
        rw [← ih]
        simp [runsOf, g]
  · intro b
    cases b with
    | true =>
      change AtEnd D.order x.index.val = _
      rw [← x.stats, small_trees]
      rfl
    | false =>
      change AtEnd (fun i : Index D => vertices D i.val) (view y) = small (y.map g)
      rw [view, small, at_map, at_map]
      congr 1
      funext r
      change vertices D r.index.val = (runsOf r.marks).length
      rw [runs_length _ D false, r.stats]
  · intro b
    cases b with
    | true =>
      change Boundary x.block.val = _
      rw [← x.trees, large_trees]
      rfl
    | false =>
      change AtEnd (fun i : Block D => size i.val) (dest y) = large (y.map g)
      rw [dest, large, at_map, at_map]
      congr 1
      funext r
      change size r.block.val = width (runsOf r.marks)
      rw [runs_width, r.trees]

theorem physical_cuts (F G : Forest) (s : Bits) : cuts (physical F G) s = k F G s := by
  unfold cuts k tally
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Free, and_iff_right (show i+1 ≤ s.length from Finset.mem_range.mp hi)]
  rfl

def projectedV (D : Library) (p : ℝ) (x y : List D.shape) (s : Bits) : ℝ :=
  (1-p) ^ (x.length + y.length - cuts (treeEnds D x y) s)

theorem lift_join {d : Runs} {l k : List Selection}
    (a : side true d = runsOf l) (c : side false d = runsOf k) :
    Join (l.map Selection.tree) (k.map Selection.tree) (expand d) := by
  rw [Join, expand_count, expand_count, a, c, runs_width, runs_width]
  exact ⟨rfl,rfl⟩

theorem lift_weight {d : Runs} {l k : List Selection}
    (a : side true d = runsOf l) (c : side false d = runsOf k) (D : Library)
    {p : ℝ} (hp : p < 1) :
    projectedV D p (l.map (D.stat true)) (k.map (D.stat false)) (bits d) =
      V p (l.map Selection.tree) (k.map Selection.tree) (expand d) := by
  have j := lift_join a c
  rw [projectedV, (tree_track a c D).cuts_eq, physical_cuts, V_eq hp j]
  have h := k_add_gaps j
  simp only [List.length_map] at h ⊢
  congr 1
  omega

end
end Growth1324.Lower.BlockRenewal
