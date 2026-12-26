module

public import Tests.Lower.Analytic.RoundedTable
public import Tests.Lower.Analytic.ThreeMarkers

/-! # What `slicePass` does not see, and what the full route refuses

Requires `autoImplicit = false`.
`slicePass` reads no anchor. It accepts the all-zero table, and any other table. The full route is
`SignedInputs`, which carries `SiteRel`. It refuses the all-zero table at every slice and for every menu,
and it accepts `seedTable`. The two sites of each pair differ in the anchor slot only. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Det
open Forest Weights Set Spatial
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. The weakness -/

def zeroTable : AnchorTable := fun _ _ _ ↦ 0

/-- WEAKNESS. The five guards of a slice pass with any anchor table at all. -/
theorem any_passes (a : AnchorTable) : Signed.slicePass (cert1900.site full1900 a) = true ∧
    Signed.slicePass (cert3500.site full3500 a) = true ∧
    Signed.slicePass (cert4870.site full4870 a) = true :=
  ⟨(pass_site _ _ a).trans pass1900,(pass_site _ _ a).trans pass3500,
    (pass_site _ _ a).trans pass4870⟩

/-- WEAKNESS. In particular they pass with every anchor set to zero. -/
theorem zero_passes : Signed.slicePass (cert1900.site full1900 zeroTable) = true ∧
    Signed.slicePass (cert3500.site full3500 zeroTable) = true ∧
    Signed.slicePass (cert4870.site full4870 zeroTable) = true := any_passes zeroTable

/-! ## 2. The refusal -/

theorem zero_cell_refused : ¬Holds (0 : SCell 20) (anchored none false .nil actual.point.2.1) := by
  intro h
  have b : Bound (0 : SCell 20).cell (anchored none false .nil actual.point.2.1) := h
  have u : anchored none false .nil actual.point.2.1*((Compact.scale 20 : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) :=
    b.mem.2
  rw [Int.cast_zero] at u
  exact (mul_pos anchor_unit_pos (Compact.Cell.pos 20)).not_ge u

/-- HOSTILE. One zero at the unpromoted empty label is enough. Nothing else about the site is used, and
no real vector on the other side can help. -/
theorem zero_site_refused {N : Finset Forest} {z : Site (SCell 20)} {s : ℝ} {A Q : Six}
    (e : z.anchor none false .nil = 0) : ¬SiteRel (rel := Holds) N z (sliceSite s A Q) := by
  intro h
  have b := h.anchor none trivial false .nil h.needs.empty
  rw [e] at b
  exact zero_cell_refused b

/-- HOSTILE. The full route is empty at such a site, although `slicePass` is one of its fields. -/
theorem zero_inputs_refused (m : Menu) (s : ℝ) {z : Site (SCell 20)}
    (e : z.anchor none false .nil = 0) : IsEmpty (Bind.SignedInputs m s z) :=
  ⟨fun h ↦ zero_site_refused e h.cells⟩

/-- HOSTILE. The twelve source premises are refused as well, whatever the other two tables are. -/
theorem zero_facts_refused (m : Menu) (near far : SliceTable 20) :
    IsEmpty (Bind.TwelveFacts m (Bind.tableOf (cert1900.site full1900 zeroTable)) near far) :=
  ⟨fun h ↦ zero_site_refused (z := cert1900.site full1900 zeroTable) rfl h.low.cells⟩

/-! ## 3. The pairs -/

/-- PAIRED. Same site apart from the anchors, same Boolean, opposite answers of the full route. -/
def Pair (m : Menu) (s : ℝ) (z : Site (SCell 20)) : Prop :=
  (Signed.slicePass {z with anchor := zeroTable} = true ∧
      IsEmpty (Bind.SignedInputs m s {z with anchor := zeroTable})) ∧
    Signed.slicePass z = true ∧ Nonempty (Bind.SignedInputs m s z)

theorem paired (m : Menu) : Pair m (19/100) (cert1900.site full1900 seedTable) ∧
    Pair m (7/20) (cert3500.site full3500 seedTable) ∧
    Pair m (487/1000) (cert4870.site full4870 seedTable) :=
  ⟨⟨⟨zero_passes.1,zero_inputs_refused m _ rfl⟩,(any_passes _).1,
      ⟨lowInputs m (seed_cells m.labels)⟩⟩,
    ⟨⟨zero_passes.2.1,zero_inputs_refused m _ rfl⟩,(any_passes _).2.1,
      ⟨nearInputs m (seed_cells m.labels)⟩⟩,
    ⟨⟨zero_passes.2.2,zero_inputs_refused m _ rfl⟩,(any_passes _).2.2,
      ⟨farInputs m (seed_cells m.labels)⟩⟩⟩

/-- POSITIVE. The smallest label set that a menu allows, so the statements about menus are not empty. -/
def tiny : Menu where
  labels := {Forest.nil,Forest.node Forest.nil Forest.nil}
  empty := by decide
  singleton := by decide
  closed := by decide
  internal := by decide

theorem tiny_paired : Pair tiny (19/100) (cert1900.site full1900 seedTable) ∧
    Pair tiny (7/20) (cert3500.site full3500 seedTable) ∧
    Pair tiny (487/1000) (cert4870.site full4870 seedTable) := paired tiny

/-! ## 4. A Boolean for the one computed entry

This test stands beside `slicePass`. It is necessary and not sufficient. -/

/-- Two valid cells, each with its ends in order, that have a common point. -/
def meets (a b : SCell 20) : Bool :=
  a.cell.ok && b.cell.ok && decide (a.cell.lo ≤ a.cell.hi ∧ b.cell.lo ≤ b.cell.hi ∧
    a.cell.lo ≤ b.cell.hi ∧ b.cell.lo ≤ a.cell.hi)

theorem meets_of {a b : SCell 20} {r : ℝ} (h : Holds a r) (k : Holds b r) : meets a b = true := by
  have x : Bound a.cell r := h
  have y : Bound b.cell r := k
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨x.ok,y.ok⟩,decide_eq_true ⟨?_,?_,?_,?_⟩⟩
  · exact (Int.cast_le (R := ℝ)).mp (x.mem.1.trans x.mem.2)
  · exact (Int.cast_le (R := ℝ)).mp (y.mem.1.trans y.mem.2)
  · exact (Int.cast_le (R := ℝ)).mp (x.mem.1.trans y.mem.2)
  exact (Int.cast_le (R := ℝ)).mp (y.mem.1.trans x.mem.2)

/-- PAIRED, by evaluation. Two cells that meet. Either one is refused if its flag is off or its ends are exchanged, although
the numbers still overlap. -/
theorem meets_paired : meets ⟨⟨0,3,true⟩⟩ ⟨⟨1,2,true⟩⟩ = true ∧
    meets ⟨⟨0,3,false⟩⟩ ⟨⟨1,2,true⟩⟩ = false ∧ meets ⟨⟨0,3,true⟩⟩ ⟨⟨1,2,false⟩⟩ = false ∧
    meets ⟨⟨2,1,true⟩⟩ ⟨⟨0,3,true⟩⟩ = false ∧ meets ⟨⟨0,3,true⟩⟩ ⟨⟨2,1,true⟩⟩ = false := by
  decide +kernel

def unitPass (z : Site (SCell 20)) : Bool :=
  Signed.slicePass z && meets (z.anchor none false .nil) seed

/-- Every accepted site passes this test. -/
theorem unit_of_inputs {m : Menu} {s : ℝ} {z : Site (SCell 20)} (h : Bind.SignedInputs m s z) :
    unitPass z = true :=
  Bool.and_eq_true_iff.mpr
    ⟨h.pass,meets_of (h.cells.anchor none trivial false .nil h.cells.needs.empty) seed_sound⟩

/-- HOSTILE, by evaluation. The zero cell does not meet the computed cell. -/
theorem zero_apart : meets 0 seed = false := by
  decide +kernel

/-- PAIRED. `zero_apart` and `unit_of_inputs` separate the tables that `slicePass` cannot separate. -/
theorem unit_paired : (unitPass (cert1900.site full1900 zeroTable) = false ∧
      unitPass (cert3500.site full3500 zeroTable) = false ∧
      unitPass (cert4870.site full4870 zeroTable) = false) ∧
    (unitPass (cert1900.site full1900 seedTable) = true ∧
      unitPass (cert3500.site full3500 seedTable) = true ∧
      unitPass (cert4870.site full4870 seedTable) = true) :=
  ⟨⟨Bool.and_eq_false_iff.mpr (.inr zero_apart),Bool.and_eq_false_iff.mpr (.inr zero_apart),
      Bool.and_eq_false_iff.mpr (.inr zero_apart)⟩,
    unit_of_inputs (lowInputs tiny (seed_cells _)),unit_of_inputs (nearInputs tiny (seed_cells _)),
    unit_of_inputs (farInputs tiny (seed_cells _))⟩

/-! ## 5. The base law, closed at the three slices -/

/-- HOSTILE. `zero_refused` has premises. Here they are discharged, so the zero vector is refused as the
full vector of the base law at each slice. `base_three` is the positive twin. -/
theorem zero_base_refused : ¬BaseLaw (19/100) zeroSix (blueAt (19/100)) ∧
    ¬BaseLaw (7/20) zeroSix (blueAt (7/20)) ∧ ¬BaseLaw (487/1000) zeroSix (blueAt (487/1000)) := by
  have p : (0 < cert1900.wideA.empty.cell.lo ∧ 0 < full1900.empty.cell.lo) ∧
      (0 < cert3500.wideA.empty.cell.lo ∧ 0 < full3500.empty.cell.lo) ∧
      (0 < cert4870.wideA.empty.cell.lo ∧ 0 < full4870.empty.cell.lo) := by
    decide +kernel
  have l := zero_refused base_value.2 good1900 det_ok.2.1
  have m := zero_refused base_value.2 good3500 det_ok.1
  have r := zero_refused base_value.2 good4870 det_ok.2.2
  rw [link_three.2.1] at l
  rw [link_three.2.2.1] at m
  rw [link_three.2.2.2] at r
  exact ⟨l red_three.1 p.1.1 p.1.2,m red_three.2.1 p.2.1.1 p.2.1.2,r red_three.2.2 p.2.2.1 p.2.2.2⟩

/-! ## 6. Near misses -/

/-- One unit above the computed cell. -/
def above : SCell 20 := ⟨⟨seed.cell.hi+1,seed.cell.hi+1,true⟩⟩

/-- HOSTILE. An anchor cell one unit above the computed upper endpoint rules out
`SignedInputs` regardless of the other entries. -/
theorem above_refused (m : Menu) (s : ℝ) {z : Site (SCell 20)}
    (e : z.anchor none false .nil = above) : IsEmpty (Bind.SignedInputs m s z) := by
  refine ⟨fun h ↦ ?_⟩
  have b := h.cells.anchor none trivial false .nil h.cells.needs.empty
  rw [e] at b
  have v : meets above seed = true := meets_of b seed_sound
  have w : meets above seed = false := by decide +kernel
  exact Bool.false_ne_true (w.symm.trans v)

/-- HOSTILE. The right numbers with the validity flag off are refused. -/
theorem flag_refused (m : Menu) (s : ℝ) {z : Site (SCell 20)}
    (e : (z.anchor none false .nil).cell.ok = false) : IsEmpty (Bind.SignedInputs m s z) := by
  refine ⟨fun h ↦ ?_⟩
  have b : Bound (z.anchor none false .nil).cell (anchored none false .nil actual.point.2.1) :=
    h.cells.anchor none trivial false .nil h.cells.needs.empty
  exact Bool.false_ne_true (e.symm.trans b.ok)

/-- POSITIVE. The three certificates give cells with a common point, as marker independence requires. -/
theorem markers_agree : meets (down cert3500.unit) seed = true ∧
    meets (down cert4870.unit) seed = true :=
  ⟨meets_of (down_sound unit_three.2.1) seed_sound,meets_of (down_sound unit_three.2.2) seed_sound⟩

/-- POSITIVE. The computed cell is sharp enough to give four digits of the anchor. -/
theorem seed_size : anchored none false .nil actual.point.2.1 ∈ Ioo (1268/1000 : ℝ) (12681/10000) := by
  have b : Bound seed.cell (anchored none false .nil actual.point.2.1) := seed_sound
  have w : 126800000000000000000 < seed.cell.lo ∧ seed.cell.hi < 126810000000000000000 := by
    decide +kernel
  have l : (126800000000000000000 : ℝ) < seed.cell.lo := by exact_mod_cast w.1
  have u : (seed.cell.hi : ℝ) < 126810000000000000000 := by exact_mod_cast w.2
  obtain ⟨i,j⟩ := b.mem
  norm_num [Compact.Cell.Holds,Compact.scale] at i j
  constructor
  · linarith only [l,i]
  linarith only [u,j]

end
end Domino.Motif.Eight.Arith.Det
