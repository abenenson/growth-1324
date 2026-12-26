module

public import Growth1324.Lower.Analytic.Labels.Slices.ThreeMarkers

/-! # One anchor table for the three slices

Requires `autoImplicit = false`. `Growth1324.Lower.Analytic.Labels.Slices.ThreeMarkers` leaves one
premise open, `AnchorCells`. It asks for cells around the anchor numbers at the actual turn size. The
marker does not occur in them, so the three slices share one table.

`seedTable` solves the premise for every label set. Its entries have three sources.
* The unpromoted empty label without depth is computed from the cells of a certificate.
* The six promoted entries of the empty label are zero, because the anchors are zero.
* Every other entry is the true anchor, rounded outward by floor and ceiling. This is a definition on
  the reals. The kernel cannot evaluate it, and it gives no digits.

So `SiteRel` holds for every menu at all three slices. No table of literals for the third group is
given here, and `debt` says exactly which entries it has to enclose. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Det
open Forest Weights Set Spatial SharedRed
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Outward rounding of a real number -/

/-- Floor and ceiling at 20 digits. Not computable. -/
def around (r : ℝ) : SCell 20 :=
  ⟨⟨⌊r*((Compact.scale 20 : ℤ) : ℝ)⌋,⌈r*((Compact.scale 20 : ℤ) : ℝ)⌉,true⟩⟩

theorem around_sound (r : ℝ) : Holds (around r) r := by
  have b : Bound (around r).cell r := ⟨rfl,Int.floor_le _,Int.le_ceil _⟩
  exact b

/-- The rounded cell is at most one unit wide, so it is not a trivial enclosure. -/
theorem around_width (r : ℝ) : (around r).cell.hi ≤ (around r).cell.lo+1 :=
  Int.ceil_le_floor_add_one _

/-! ## 2. The one anchor that a certificate reaches -/

/-- `(1-div*pure)/cs` in the cells of a certificate. By `anchor_unit` the marker cancels. -/
def Cert.unit (d : Cert) : Num :=
  (1-d.tab.red.div*pureOf redsC (mark d.k))/d.tab.red.cs

theorem Cert.unit_sound {d : Cert} (g : d.Good) (w : safeB d.tab.red.cs = true) :
    Holds d.unit (anchored none false .nil actual.point.2.1) := by
  have H := cellSound 31
  have q := safeB_iff.mp w
  have nz : chosen.cs d.real actual.point.2.1 ≠ 0 := Promoted.guard_ne q g.facts.red.cs
  have e : anchored none false .nil actual.point.2.1 =
      (1-redDiv actual.point.2.1 d.real*pureValue d.real actual.point.2.1)/
        chosen.cs d.real actual.point.2.1 := by
    rw [eq_div_iff nz,mul_comm]
    exact anchor_unit g.inside
  rw [e]
  exact H.div q (H.sub H.one (H.mul g.facts.red.div g.pure)) g.facts.red.cs

theorem cs_safe : safeB cert1900.tab.red.cs = true ∧ safeB cert3500.tab.red.cs = true ∧
    safeB cert4870.tab.red.cs = true := by
  decide +kernel

/-- Three certificates at three markers enclose the same number. -/
theorem unit_three : Holds cert1900.unit (anchored none false .nil actual.point.2.1) ∧
    Holds cert3500.unit (anchored none false .nil actual.point.2.1) ∧
    Holds cert4870.unit (anchored none false .nil actual.point.2.1) :=
  ⟨Cert.unit_sound good1900 cs_safe.1,Cert.unit_sound good3500 cs_safe.2.1,
    Cert.unit_sound good4870 cs_safe.2.2⟩

/-- The computed entry, from the low slice. -/
def seed : SCell 20 := down cert1900.unit

theorem seed_sound : Holds seed (anchored none false .nil actual.point.2.1) :=
  down_sound unit_three.1

/-! ## 3. The shared table -/

/-- Computed, zero, or the rounded true anchor. See the head of the file. -/
def seedTable : AnchorTable
  | none, false, .nil => seed
  | _, true, .nil => 0
  | k, c, u => around (anchored k c u actual.point.2.1)

/-- `AnchorCells` has a solution for every label set. No anchor number is assumed. -/
theorem seed_cells (N : Finset Forest) : AnchorCells N seedTable := by
  intro k _ c u _
  have r (k : Option ℕ) (c : Bool) (u : Forest) :
      Holds (around (anchored k c u actual.point.2.1)) (anchored k c u actual.point.2.1) :=
    around_sound _
  cases c with
  | false =>
    cases k with
    | none =>
      cases u with
      | nil => exact seed_sound
      | node c a => exact r none false (.node c a)
    | some d =>
      cases u with
      | nil => exact r (some d) false .nil
      | node c a => exact r (some d) false (.node c a)
  | true =>
    cases u with
    | nil =>
      rw [anchor_blank]
      cases k with
      | none => exact (cellSound 20).zero
      | some d => exact (cellSound 20).zero
    | node c a =>
      cases k with
      | none => exact r none true (.node c a)
      | some d => exact r (some d) true (.node c a)

/-- The entries settled by a certificate or by `anchor_blank`. At the six near depths these are seven. -/
def Known : Option ℕ → Bool → Forest → Prop
  | none, false, .nil => True
  | _, true, .nil => True
  | _, _, _ => False

/-- WHAT IS LEFT. A table that agrees with `seedTable` at the known entries solves `AnchorCells`
exactly when it encloses the other anchors. A table of literals still has to supply those. -/
theorem debt {N : Finset Forest} {a : AnchorTable}
    (e : ∀ k c u, Known k c u → a k c u = seedTable k c u) :
    AnchorCells N a ↔ ∀ k, Near k → ∀ c, ∀ u ∈ N, ¬Known k c u →
      Holds (a k c u) (anchored k c u actual.point.2.1) := by
  refine ⟨fun h k n c u hu _ ↦ h k n c u hu,fun h k n c u hu ↦ ?_⟩
  by_cases i : Known k c u
  · rw [e k c u i]
    exact seed_cells N k n c u hu
  exact h k n c u hu i

/-! ## 4. The site relation at the three slices -/

/-- For a label set satisfying `Needs`, `AnchorCells` gives `SiteRel` at all three slices. -/
theorem site_three {N : Finset Forest} (n : Needs N) {a : AnchorTable} (ha : AnchorCells N a) :
    SiteRel (rel := Holds) N (cert1900.site full1900 a)
        (Promoted.blueSite (19/100) (fullAt (19/100))) ∧
      SiteRel (rel := Holds) N (cert3500.site full3500 a)
        (Promoted.blueSite (7/20) (fullAt (7/20))) ∧
      SiteRel (rel := Holds) N (cert4870.site full4870 a)
        (Promoted.blueSite (487/1000) (fullAt (487/1000))) := by
  have l := Cert.siteRel base_value.2 good1900 ok1900 det_ok.2.1 n ha
  have m := Cert.siteRel base_value.2 good3500 ok3500 det_ok.1 n ha
  have r := Cert.siteRel base_value.2 good4870 ok4870 det_ok.2.2 n ha
  rw [link_three.2.1] at l
  rw [link_three.2.2.1] at m
  rw [link_three.2.2.2] at r
  exact ⟨l,m,r⟩

/-- All twelve fields at the three slices, for every menu. There is no premise left. -/
theorem site_menu (m : Menu) :
    SiteRel (rel := Holds) m.labels (cert1900.site full1900 seedTable)
        (Promoted.blueSite (19/100) (fullAt (19/100))) ∧
      SiteRel (rel := Holds) m.labels (cert3500.site full3500 seedTable)
        (Promoted.blueSite (7/20) (fullAt (7/20))) ∧
      SiteRel (rel := Holds) m.labels (cert4870.site full4870 seedTable)
        (Promoted.blueSite (487/1000) (fullAt (487/1000))) :=
  site_three (MenuNeeds.menu_needs m) (seed_cells m.labels)

/-- The signed inputs of the three slices. The table is shared. -/
def lowInputs (m : Menu) {a : AnchorTable} (ha : AnchorCells m.labels a) :
    Bind.SignedInputs m (19/100) (cert1900.site full1900 a) :=
  Cert.inputs base_value.2 good1900 ok1900 det_ok.2.1 ha pass1900 link_three.2.1
def nearInputs (m : Menu) {a : AnchorTable} (ha : AnchorCells m.labels a) :
    Bind.SignedInputs m (7/20) (cert3500.site full3500 a) :=
  Cert.inputs base_value.2 good3500 ok3500 det_ok.1 ha pass3500 link_three.2.2.1
def farInputs (m : Menu) {a : AnchorTable} (ha : AnchorCells m.labels a) :
    Bind.SignedInputs m (487/1000) (cert4870.site full4870 a) :=
  Cert.inputs base_value.2 good4870 ok4870 det_ok.2.2 ha pass4870 link_three.2.2.2

end
end Domino.Motif.Eight.Arith.Det
