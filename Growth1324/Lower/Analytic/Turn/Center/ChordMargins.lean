module

public import Growth1324.Lower.Analytic.Turn.Center.ChordBounds

/-! # Uniform margins on the path and shifted exit faces -/
@[expose] public section
namespace Domino.Motif.Eight.ChordSigns
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Set
variable {s t z : ℝ}

/-- Project to the center line at the point's own time. -/
theorem lineMem (ht : t ∈ Icc tlo thi) :
    (Station.center.1, t, Station.center.2.2) ∈ seed := by
  exact ⟨⟨le_rfl, ht.1, sub_le_self _ (by norm_num)⟩,
    le_rfl, ht.2, le_add_of_nonneg_right (by norm_num)⟩

/-- The mean value point may vary with all three coordinates of the target.
The time displacement vanishes by construction, even at a time boundary. -/
theorem chord (ht : t ∈ Icc tlo thi) (hs : s ∈ Icc left finish) (hz : z ∈ Icc zlo zhi) :
    ∃ a b r : ℝ, 1029/1000 ≤ a ∧ a ≤ 1030/1000 ∧ -293/1000 ≤ b ∧ b ≤ -292/1000 ∧
      -30/10^31 ≤ r ∧ r ≤ 18/10^31 ∧
      G (s,t,z) - r = (s - Station.center.1)*a + (z - Station.center.2.2)*b := by
  let c : Point := (Station.center.1, t, Station.center.2.2)
  have hc : c ∈ seed := lineMem ht
  have hp : (s,t,z) ∈ wide := ⟨⟨hs.1, ht.1, hz.1⟩, hs.2, ht.2, hz.2⟩
  have seg : segment ℝ c (s,t,z) ⊆ wide :=
    (convex_point _ _).segment_subset (seed_wide hc) hp
  obtain ⟨u, hu, e⟩ := scalar_chord (f := G) (x := c) (y := (s,t,z))
    (fun _ h ↦ (ordered_remainder.station (wide_rect (seg h))).2.1.differentiableAt)
  obtain ⟨sa, sb, za, zb⟩ := gradient (seg hu)
  obtain ⟨lo, hi⟩ := seedResidual hc
  refine ⟨part true G u, part false G u, G c, sa, sb, za, zb, lo, hi, ?_⟩
  have d : (s,t,z) - c = (s - Station.center.1, 0, z - Station.center.2.2) :=
    Prod.ext rfl (Prod.ext (sub_self t) rfl)
  rw [e, d, fixed_linear]

/-- Lower path margin throughout the time window. -/
theorem pathLow (ht : t ∈ Icc tlo thi) :
    1/10^28 < G (left, t, zlo) := by
  have hs : left ∈ Icc left finish := by
    norm_num [left, finish, Station.center]
  have hz : zlo ∈ Icc zlo zhi := by
    norm_num [zlo, zhi, Station.center]
  obtain ⟨a, b, r, al, au, bl, bu, rl, ru, e⟩ := chord ht hs hz
  norm_num [left, zlo, Station.center] at e ⊢
  linarith only [e, rl, au, bu]

/-- Upper path margin throughout the time window. -/
theorem pathHigh (ht : t ∈ Icc tlo thi) :
    G (finish, t, zhi) < -(1/10^28) := by
  have hs : finish ∈ Icc left finish := by
    norm_num [left, finish, Station.center]
  have hz : zhi ∈ Icc zlo zhi := by
    norm_num [zlo, zhi, Station.center]
  obtain ⟨a, b, r, al, au, bl, bu, rl, ru, e⟩ := chord ht hs hz
  norm_num [finish, zhi, Station.center] at e ⊢
  linarith only [e, ru, au, bu]

/-- Lower margin at the shifted exit. -/
theorem exitLow (ht : t ∈ Icc tlo thi) :
    1/10^28 < G (right, t, exitMid - exitRad) := by
  have hs : right ∈ Icc left finish := by
    norm_num [left, right, finish, Station.center]
  have hz : exitMid - exitRad ∈ Icc zlo zhi := by
    norm_num [zlo, zhi, exitMid, exitRad, Station.center]
  obtain ⟨a, b, r, al, au, bl, bu, rl, ru, e⟩ := chord ht hs hz
  norm_num [right, exitMid, exitRad, Station.center] at e ⊢
  linarith only [e, rl, al, bl]

/-- Upper margin at the shifted exit. -/
theorem exitHigh (ht : t ∈ Icc tlo thi) :
    G (finish, t, exitMid + exitRad) < -(1/10^28) := by
  have hs : finish ∈ Icc left finish := by
    norm_num [left, finish, Station.center]
  have hz : exitMid + exitRad ∈ Icc zlo zhi := by
    norm_num [zlo, zhi, exitMid, exitRad, Station.center]
  obtain ⟨a, b, r, al, au, bl, bu, rl, ru, e⟩ := chord ht hs hz
  norm_num [finish, exitMid, exitRad, Station.center] at e ⊢
  linarith only [e, ru, au, bu]

/-- Returning the exit to the crossing center reverses its upper sign. -/
theorem unshifted (ht : t ∈ Icc tlo thi) :
    1/10^28 < G (finish, t, Station.center.2.2 + exitRad) := by
  have hs : finish ∈ Icc left finish := by
    norm_num [left, finish, Station.center]
  have hz : Station.center.2.2 + exitRad ∈ Icc zlo zhi := by
    norm_num [zlo, zhi, exitRad, Station.center]
  obtain ⟨a, b, r, al, au, bl, bu, rl, ru, e⟩ := chord ht hs hz
  norm_num [finish, exitRad, Station.center] at e ⊢
  linarith only [e, rl, al, bl]

end Domino.Motif.Eight.ChordSigns
