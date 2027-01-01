module

public import Growth1324.Lower.RoundedParents.Expansion

@[expose] public section

/-! A selection records the original tree and the whole composition.
Projection is computed before grouping by the resulting shape. -/
namespace Growth1324.Lower.RoundedParents
open Growth1324.Forest.Trace TreeGaps BlockRenewal
noncomputable section

def mask (x : Bool) := if x then heads else lasts
def keep (x : Bool) := if x then Roots else EndRoots
def project (x : Bool) := if x then projectX else projectY
def stat (x : Bool) (s : Selection) :=
  (project x [s.tree] (mask x s.runs)).headD leaf

theorem mask_inj (x : Bool) : Function.Injective (mask x) := by
  cases x
  · exact lasts_inj
  · exact heads_inj

theorem start (u : List ℕ) (h : 0 < width u) : ∃ b, heads u = true :: b := by
  cases u with
  | nil => exact (Nat.lt_irrefl _ h).elim
  | cons n u => exact ⟨_, heads_cons n u⟩

theorem selection_X (s : Selection) :
    ∃ A b, s.tree = node A ∧ heads s.runs = true :: b ∧
      b.length = size A ∧ stat true s = node (projectX A b) := by
  obtain ⟨A, ha⟩ := children s.tree
  obtain ⟨b, hb⟩ := start s.runs (by rw [s.full]; exact (tree_counts _).2.2)
  have len := heads_length s.runs
  rw [hb, List.length_cons, s.full, ha, half_node] at len
  have el := Nat.succ.inj len
  refine ⟨A,b,ha,hb,el,?_⟩
  change (projectX [s.tree] (heads s.runs)).headD leaf = _
  rw [ha, hb, projectX_node el]
  rfl

theorem selection_Y (s : Selection) :
    ∃ A b, s.tree = node A ∧ lasts s.runs = b ++ [true] ∧
      b.length = size A ∧ stat false s = node (projectY A b) := by
  obtain ⟨A, ha⟩ := children s.tree
  obtain ⟨c, hc⟩ := start s.runs.reverse (by rw [width_rev, s.full]; exact (tree_counts _).2.2)
  have hb : lasts s.runs = c.reverse ++ [true] := by simp [lasts, hc]
  have len := lasts_length s.runs
  rw [hb, List.length_append, s.full, ha, half_node] at len
  have el : c.reverse.length = size A := Nat.succ.inj len
  refine ⟨A,c.reverse,ha,hb,el,?_⟩
  change (projectY [s.tree] (lasts s.runs)).headD leaf = _
  rw [ha, hb, projectY_node el]
  rfl

theorem marks_project (x : Bool) (l : List Selection) :
    keep x (l.map Selection.tree) (mask x (runsOf l)) ∧
    project x (l.map Selection.tree) (mask x (runsOf l)) = l.map (stat x) := by
  induction l with
  | nil =>
    cases x
    · exact ⟨EndRoots.nil, projectY_empty (F := []) (b := []) rfl rfl⟩
    · exact ⟨Roots.nil, projectX_empty (F := []) (b := []) rfl rfl⟩
  | cons s l ih =>
    rw [List.map_cons, List.map_cons, show runsOf (s :: l) = s.runs ++ runsOf l by rfl]
    cases x with
    | true =>
      obtain ⟨A,b,ha,hb,len,hs⟩ := selection_X s
      change Roots _ (heads (runsOf l)) ∧ projectX _ (heads (runsOf l)) = _ at ih
      change Roots _ (heads _) ∧ projectX _ (heads _) = _
      rw [ha, heads_append, hb, ih.1.cons_X len, ih.2, hs]
      exact ⟨.cons len ih.1, rfl⟩
    | false =>
      obtain ⟨A,b,ha,hb,len,hs⟩ := selection_Y s
      change EndRoots _ (lasts (runsOf l)) ∧ projectY _ (lasts (runsOf l)) = _ at ih
      change EndRoots _ (lasts _) ∧ projectY _ (lasts _) = _
      rw [ha, lasts_append, hb, EndRoots.cons_Y len ih.1, ih.2, hs]
      exact ⟨.cons len ih.1, rfl⟩

theorem single_project (x : Bool) (s : Selection) :
    project x [s.tree] (mask x s.runs) = [stat x s] := by
  simpa [runsOf] using (marks_project x [s]).2

theorem stat_half (x : Bool) (s : Selection) : half (stat x s) = s.runs.length := by
  have h := congrArg size (single_project x s)
  rw [size_cons, show size [] = 0 by rfl, Nat.add_zero] at h
  rw [← h]
  have e : size [s.tree] = width s.runs := by rw [size_cons, s.full]; rfl
  cases x
  · exact (size_Y ((lasts_length _).trans e.symm)).trans (lasts_count _)
  · exact (size_X ((heads_length _).trans e.symm)).trans (heads_count _)

theorem unit_tree {a : Tree} (h : half a = 1) : a = leaf := by
  obtain ⟨A,rfl⟩ := children a
  rw [half_node] at h
  rw [empty_of_size (by omega : size A = 0)]
  rfl

theorem stat_root (x : Bool) (a : Tree) : stat x (root a) = leaf :=
  unit_tree (stat_half x (root a))

end
end Growth1324.Lower.RoundedParents
