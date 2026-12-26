import Growth1324.Upper.Layers.MaskRecovery
import Growth1324.Upper.Layers.LayerBound
import Tests.Upper.Layers.Growth

open StanleyWilf Walk SourceOrder Placement RootCut
noncomputable section
namespace CoverageTests

theorem empty_excluded : ¬ Indecomposable zeroBlock := by
  exact fun h => Nat.lt_irrefl 0 h.1

theorem single_piece (p : Av 1) : Indecomposable ⟨1,p⟩ := by
  refine ⟨Nat.zero_lt_one,?_⟩
  rintro ⟨a,b,ha,hb,e⟩
  have eq : 1 = a.1 + b.1 := congrArg Sigma.fst e
  omega

theorem single_code (p : Av 1) (l : List Edge) : Represents ⟨1,p⟩ l ↔ l = [] := by
  have only (r : List Edge) (h : Represents ⟨1,p⟩ r) : r = [] := by
    obtain ⟨link,sz⟩ := represented_size h
    cases r with
    | nil => rfl
    | cons a t =>
      have pos := link.2.1
      change 1 + (cost a + weight cost t) = 1 at sz
      omega
  refine ⟨only l,?_⟩
  rintro rfl
  obtain ⟨r,h⟩ := represents_piece p (single_piece p)
  exact only r h ▸ h

def falling : Av 2 := ⟨Fin.revPerm,by
  intro i j k l ij jk
  omega
  ⟩

theorem stalled : ¬ Indecomposable ⟨2,falling⟩ := by
  exact skew_cut falling 1 1 (by decide) (by decide) (by decide) (by decide)

theorem wrong_end : Weave [true,false] [0] [1] ([0,1] : List ℕ) ∧
    ¬ Ordered leaf leaf [true,false] := by
  exact ⟨.first 0 (.second 1 .nil),fun h => (show ¬ Ends [true,false] by
    unfold Ends
    decide) h.2.2⟩

theorem first_last {n} (p : Av n) (hn : 0 < n) (last : read ⟨n,p⟩ (n-1) = n-1) :
    Indecomposable ⟨n,p⟩ := by
  refine ⟨hn,?_⟩
  rintro ⟨a,b,ha,hb,e⟩
  have eq : n = a.1 + b.1 := congrArg Sigma.fst e
  rw [e,read_pair a b _ (by omega),ite_eq_right (by omega),Walk.read,
    dite_eq_left (show n-1-a.1 < b.1 by omega)] at last
  have bound := (b.2.val ⟨n-1-a.1,by omega⟩).isLt
  omega

def three : Av 3 := ⟨Equiv.swap 0 1,by
  intro i j k l ij jk kl
  omega
  ⟩

def step : Edge := ⟨leaf,leaf,[false,true],(GapOrder.byVertices _ _ _).mpr
    ⟨rfl,rfl,.inr rfl⟩,WalkTests.noFour rfl _ _⟩

theorem two_turns : Indecomposable ⟨3,three⟩ ∧ Represents ⟨3,three⟩ [step,step] ∧
    ¬ Represents ⟨3,three⟩ [step] := by
  refine ⟨first_last three (by decide) (by decide),?_,fun h => ?_⟩
  · have tr (i : Fin 3) : Tracks leaf.mirror [i] [i] := .node i .nil .nil
    change Layout leaf [step,step] ([2,0,1] : List (Fin 3)) [0,1,2]
    refine ⟨rfl,Nat.zero_lt_one,[0],[0],[2],[2,0],[1,2],[1],tr 0,
      .second 2 (.first 0 .nil),rfl,rfl,?_⟩
    exact ⟨rfl,Nat.zero_lt_one,[2],[2],[1],[1,2],[1],[],tr 2,
      .second 1 (.first 2 .nil),rfl,rfl,tr 1⟩
  exact (show 2 ≠ 3 by decide) (represented_size h).2

/-- Values in position order are 0,4,1,2,3. -/
def plot (i : Fin 5) : Fin 5 :=
  if i = 0 then 0 else if i = 1 then 4 else ⟨i.val-1,by omega⟩

theorem plot_inj : Function.Injective plot := by
  unfold Function.Injective
  decide

theorem plot_avoids : Avoids (Equiv.ofBijective plot plot_inj.bijective_of_finite) := by
  intro i j k l ij jk kl _ kj jl
  change plot k < plot j at kj
  change plot j < plot l at jl
  by_cases h : j = 1
  · subst j
    have e : plot 1 = 4 := by decide
    rw [e] at jl
    omega
  have j0 : j ≠ 0 := by omega
  have k0 : k ≠ 0 := by omega
  have k1 : k ≠ 1 := by omega
  simp only [plot,ite_eq_right j0,ite_eq_right k0,ite_eq_right k1,ite_eq_right h] at kj
  change k.val - 1 < j.val - 1 at kj
  omega

def sample : Av 5 := ⟨_,plot_avoids⟩

def parent := Forest.node leaf .nil
def fork := parent.join leaf
def letters := [false,true,false,true,true]

theorem unreflected : Four fork.path parent.path letters := by
  refine ⟨[],[],[],[],[true],rfl,?_,?_⟩
  · exact ⟨[],leaf.path,[],rfl,balanced leaf,by decide,by decide,rfl⟩
  exact ⟨[],leaf.path,leaf.path,rfl,balanced leaf,rfl,by decide,by decide⟩

theorem reflected : Ordered fork parent letters ∧
    ¬ Four fork.mirror.path parent.mirror.path letters := by
  refine ⟨(GapOrder.byVertices _ _ _).mpr ⟨rfl,rfl,.inr rfl⟩,?_⟩
  apply pair_law sample true fork parent [1,3,4] [1,4,3] [2,0] [0,2] [0,1,2,3,4] letters
  · exact Tracks.node 1 .nil (.node 3 (.node 4 .nil .nil) .nil)
  · exact Tracks.node 2 (.node 0 .nil .nil) .nil
  · unfold Runs
    decide
  · unfold Runs
    decide
  · unfold Runs
    decide
  · intro i hi k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hk
    rcases hi with rfl|rfl|rfl <;> rcases hk with rfl|rfl <;> decide
  exact .second 0 (.first 1 (.second 2 (.first 3 (.first 4 .nil))))

theorem rejected : ¬ ∃ e : Edge, e.first = fork.mirror ∧ e.second = parent.mirror ∧
    e.mask = letters := by
  rintro ⟨e,hf,hg,hw⟩
  have h := e.avoids
  rw [hf,hg,hw,Forest.mirror_mirror,Forest.mirror_mirror] at h
  exact h unreflected

theorem accepted : ∃ e : Edge, e.first = fork ∧ e.second = parent ∧ e.mask = letters := by
  exact ⟨⟨fork,parent,letters,reflected.1,reflected.2⟩,rfl,rfl,rfl⟩

theorem occurrence : ¬ Avoids (Equiv.swap (1 : Fin 4) 2) := by
  intro h
  exact h 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end CoverageTests
