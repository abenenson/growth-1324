module

public import Growth1324.Lower.Analytic.Turn.Station.Ordered.PartialDerivatives

/-! # Scalar mean values and ordered chords in the marker and value plane -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section


/-- Each scalar function receives its own intermediate point. -/
theorem scalar_chord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {f : E → ℝ} (d : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z) :
    ∃ z ∈ segment ℝ x y, f y - f x = fderiv ℝ f z (y-x) := by
  let L := fun t : ℝ ↦ x + t • (y-x)
  have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : L t ∈ segment ℝ x y := by
    rw [segment_eq_image']
    exact ⟨t,ht,rfl⟩
  have slope (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (f ∘ L) (fderiv ℝ f (L t) (y-x)) t := by
    have l : HasDerivAt L (y-x) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
    exact (d _ (mem t ht)).hasFDerivAt.comp_hasDerivAt t l
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope (f ∘ L)
    (fun t ↦ fderiv ℝ f (L t) (y-x)) zero_lt_one
    (show ContinuousOn (f ∘ L) (Icc 0 1) from
      fun u hu ↦ (slope u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ slope u (Ioo_subset_Icc_self hu))
  refine ⟨L t,mem _ (Ioo_subset_Icc_self ht),?_⟩
  simpa [Function.comp_def,L] using e.symm

/-- Fixed-size linearization in the two active directions. -/
theorem fixed_linear (f : Point → ℝ) (z : Point) (a b : ℝ) :
    fderiv ℝ f z (a,0,b) = a * part true f z + b * part false f z := by
  have e : ((a,0,b) : Point) = a • (1,0,0) + b • (0,0,1) := by ext <;> simp
  rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rfl

theorem convex_point (x y : Point) : Convex ℝ (Icc x y) := by
  intro u hu v hv a b ha hb hab
  have k {x y u v : ℝ} (l : x ≤ u) (r : u ≤ y) (m : x ≤ v) (n : v ≤ y) :
      a • u + b • v ∈ Icc x y :=
    convex_Icc x y ⟨l,r⟩ ⟨m,n⟩ ha hb hab
  have p := k hu.1.1 hu.2.1 hv.1.1 hv.2.1
  have q := k hu.1.2.1 hu.2.2.1 hv.1.2.1 hv.2.2.1
  have r := k hu.1.2.2 hu.2.2.2 hv.1.2.2 hv.2.2.2
  exact ⟨⟨p.1,q.1,r.1⟩,p.2,q.2,r.2⟩

/-- Tangent comparison for comparable endpoints only. -/
theorem Ordered.chord {f : Point → ℝ} (h : Ordered 1 f)
    {x y : Point} (hx : x ∈ rect) (hy : y ∈ rect)
    (same : x.2.1 = y.2.1) (ord : x ≤ y ∨ y ≤ x) :
    fderiv ℝ f x (y-x) ≤ f y - f x := by
  have seg : segment ℝ x y ⊆ rect := (convex_point _ _).segment_subset hx hy
  obtain ⟨z,hz,eq⟩ := scalar_chord (x := x) (y := y)
    (fun u hu ↦ (h.base.an u (seg hu)).differentiableAt)
  have hr := seg hz
  have diff : y-x = (y.1-x.1,0,y.2.2-x.2.2) :=
    Prod.ext rfl (Prod.ext (sub_eq_zero.mpr same.symm) rfl)
  rw [eq,diff,fixed_linear,fixed_linear]
  have m (i : Bool) : MonotoneOn (part i f) rect := (h.2 i).base.mono
  rcases ord with e|e
  · have l : x ≤ z := ((convex_point x y).segment_subset
      (left_mem_Icc.mpr e) (right_mem_Icc.mpr e) hz).1
    exact add_le_add (mul_le_mul_of_nonneg_left (m true hx hr l) (sub_nonneg.mpr e.1))
      (mul_le_mul_of_nonneg_left (m false hx hr l) (sub_nonneg.mpr e.2.2))
  have l : z ≤ x := ((convex_point y x).segment_subset
    (right_mem_Icc.mpr e) (left_mem_Icc.mpr e) hz).2
  exact add_le_add (mul_le_mul_of_nonpos_left (m true hr hx l) (sub_nonpos.mpr e.1))
    (mul_le_mul_of_nonpos_left (m false hr hx l) (sub_nonpos.mpr e.2.2))

end
end Domino.Motif.Eight.Station
