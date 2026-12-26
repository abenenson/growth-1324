module

public import Growth1324.Lower.Analytic.Slope.Turn.TurnTable

/-! # The fixed line of the slope test, as twelve certified cells

`gammaLine` is the response of each nonempty label's promoted row to one unit of its outer anchor. The slope test multiplies it
by the anchor total, so its cells are needed once and for all rows. They depend on no menu, label, rate or anchor.

* Section 1: `JetFacts` for every closed set of labels, with a table that rounds each true anchor outward. The
  table exists for every number and is never evaluated. It only fills the slot `anchor`, which the line does not
  read.
* Section 2: the twelve cells as literals. One closed kernel evaluation, `line_cells`, compares them with the
  recursion at the turn site.

No premise is left open: `line_facts` can be used as it stands. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory.SlopePage
open Forest Station Spatial Arith
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Jets at the turn for every closed label set -/

/-- The narrowest cell around a real number. It is used in proofs only. -/
def outer (q : ℕ) (r : ℝ) : Compact.Cell q :=
  ⟨⌊r*((Compact.scale q : ℤ):ℝ)⌋,⌈r*((Compact.scale q : ℤ):ℝ)⌉,true⟩

theorem outer_bound {q : ℕ} (r : ℝ) : Bound (outer q r) r := ⟨rfl,Int.floor_le _,Int.le_ceil _⟩

/-- The true anchors, rounded outward. -/
def trueTable : Det.AnchorTable := fun k c u ↦ ⟨outer 20 (anchored k c u actual.point.2.1)⟩

theorem true_cells (N : Finset Forest) : Det.AnchorCells N trueTable :=
  fun _ _ _ _ _ ↦ outer_bound _

theorem true_jets {N : Finset Forest} (n : Needs N) : JetFacts N (turnSite trueTable) :=
  turnFacts n (true_cells N) turn_ok

/-- The empty label alone is a closed set. -/
theorem empty_needs : Needs {Forest.nil} where
  empty := Finset.mem_singleton_self _
  kids u hu x hx := by
    rw [Finset.mem_singleton.mp hu] at hx
    simp [pairOf] at hx
  parts u hu x hx := by
    rw [Finset.mem_singleton.mp hu] at hx
    rw [show x = (.nil,.nil) from List.mem_singleton.mp hx]
    exact ⟨Finset.mem_singleton_self _,Finset.mem_singleton_self _⟩

/-! ## 2. The literal cells -/

/-- Value and slope of the six coordinates, in units of 1e-20. -/
def lineCells : Terms 8 where
  val := ![⟨0,0,true⟩,
    ⟨0,0,true⟩,
    ⟨-56562707216390341310,-56562707216390341065,true⟩,
    ⟨-17313603642321616315,-17313603642321616210,true⟩,
    ⟨-3310579125633872282,-3310579125633872238,true⟩,
    ⟨-5511797261093067131,-5511797261093067066,true⟩]
  slope := ![⟨0,0,true⟩,
    ⟨0,0,true⟩,
    ⟨195601579316898284930,195601579345962523918,true⟩,
    ⟨56113136766135642751,56113136775969474151,true⟩,
    ⟨10013749970878554983,10013749972936922570,true⟩,
    ⟨16673449481033189095,16673449484461666186,true⟩]

/-- The twelve comparisons, evaluated with the all-zero anchor table. -/
theorem line_cells : ∀ i : Fin 6,
    (termsOf (gammaOf (turnSite fun _ _ _ ↦ 0))).val i = lineCells.val i ∧
      (termsOf (gammaOf (turnSite fun _ _ _ ↦ 0))).slope i = lineCells.slope i := by
  decide +kernel

/-- The same literal at every anchor table. This is the premise `lineRead` of `LineHalf.ofPages`. -/
theorem line_read (a : Det.AnchorTable) : termsOf (gammaOf (turnSite a)) = lineCells := by
  have e : gammaOf (turnSite a) = gammaOf (turnSite fun _ _ _ ↦ 0) := rfl
  have v := funext fun i ↦ (line_cells i).1
  have s := funext fun i ↦ (line_cells i).2
  rw [e]
  exact congr (congrArg Terms.mk v) s

/-- THE FIXED LINE. Value and slope of all six coordinates of `gammaLine` at the marker of the turn. -/
theorem line_facts : TermFacts lineCells gammaLine := by
  have j := true_jets empty_needs
  have v := (jetSound (12+8)).gammaRel j.site j.red j.depth
  rw [gamma_point] at v
  rw [← line_read trueTable]
  exact termsBound (F := gammaSix) v

end
end Domino.Motif.Eight.Trajectory.SlopePage
