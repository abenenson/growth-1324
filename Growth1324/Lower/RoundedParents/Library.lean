module

public import Growth1324.Lower.RoundedParents.Selections

@[expose] public section

/-! Only the true alphabet varies. All nonempty projected forests within
the order cap are supported, independently of the finite sample. -/
namespace Growth1324.Lower.RoundedParents
open Growth1324.Forest.Trace TreeGaps BlockRenewal
noncomputable section
variable {m : ℕ} (hm : 2 ≤ m) (S : Finset Tree)

def trees : Library where
  shape := Tree
  order := half
  pos t := (tree_counts t).2.2
  single := leaf
  one := rfl
  pair := node [leaf]
  two := rfl
  m := m
  bound := hm
  alphabet := S
  support _ := True
  flats _ _ _ := trivial
  double := trivial
  stat := stat
  ranks := stat_half
  roots := stat_root false

def reading : MaskedJoins.ReadingMap (trees hm S) where
  tree a := a
  order _ := rfl
  unitShape _ _ _ h := unit_tree h

theorem index_finite : Finite (Index (trees hm S)) := by
  apply Set.finite_univ_iff.mp
  refine Set.Finite.of_injOn (f := fun x : Index (trees hm S) => row x.val) ?_
    (fun _ _ _ _ e => Subtype.ext (row_injective e))
    (finite_words (Set.finite_univ (α := Bool)) (m+m))
  intro x _
  refine ⟨?_, fun _ _ => trivial⟩
  have h : size x.val ≤ m := x.property.2.1
  exact (Growth1324.Forest.Cuts.binary_length (row x.val)).trans_le (Nat.add_le_add
    ((row_count x.val true).trans_le h) ((row_count x.val false).trans_le h))

theorem forest_id (I : Forest) : (reading hm S).forest I = I := by
  change I.map (fun a => a) = I
  simp

theorem reading_project (x : Bool) (r : Reading (trees hm S) x) :
    project x r.block.val (mask x (runsOf r.marks)) = r.index.val := by
  rw [← r.trees, (marks_project x r.marks).2]
  exact r.stats

theorem lower_project (y : List (Reading (trees hm S) false)) :
    projectY (glue (dest y)) (lasts (runsOf (lower y))) = shapes (view y) := by
  rw [← lower_trees]
  exact (marks_project false (lower y)).2.trans (lower_stats y)

/-- No markedness or simplicity premise is added to the imported test. -/
theorem excludes (F : Finset Tree) :
    Excludes (D := MaskedJoins.library (trees hm S) F) (reading hm S).test := by
  intro x y d hx hy p
  have j := lift_join hx hy
  rw [x.trees, lower_trees] at j
  refine (expand_legal j ?_).2
  rw [hx, hy]
  have ey : projectY (glue (dest y)) (lasts (runsOf (lower y))) = shapes (view y) :=
    lower_project hm F y
  have e : projectX x.block.val (heads (runsOf x.marks)) = x.index.val :=
    reading_project hm F true x
  rw [e, ey]
  have h := (((reading hm F).primitive_iff x.index (view y) (bits d)).mp p).1.1
  exact Eq.mp (congrArg₂ (fun U V => Legal U V (bits d))
    (forest_id hm F x.index.val) (forest_id hm F (shapes (view y)))) h

def entire (t : Tree) : Selection :=
  ⟨t, List.replicate (half t) 0, by
    rw [← heads_length, heads_zero, List.length_replicate]⟩

theorem entire_stat (x : Bool) (t : Tree) : stat x (entire t) = t := by
  have h := single_project x (entire t)
  have sz : size [t] = half t := by rw [size_cons]; rfl
  have e : mask x (entire t).runs = List.replicate (size [t]) true := by
    rw [sz]
    cases x
    · exact lasts_zero _
    · exact heads_zero _
  rw [e] at h
  have eq : project x [t] (List.replicate (size [t]) true) = [t] := by
    cases x
    · exact projectY_all _
    · exact projectX_all _
  exact (List.cons.inj (h.symm.trans eq)).1

theorem full (d : Tree) : VectorSupport.Full (trees hm S) Set.univ d :=
  ⟨entire d, trivial, rfl, entire_stat false d, stat_root true d⟩

end
end Growth1324.Lower.RoundedParents
