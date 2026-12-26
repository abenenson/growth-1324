module

public import Growth1324.Lower.Analytic.Crossing.FirstFlatPoint

/-! # Local analytic inversion and gluing of stationary boxes -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

/-- Parameter line on the image side of the stationary equations. -/
def axis8 (s : ℝ) : Point := (s,0,0)

/-- `Section8` tests nonsingularity along the section. `section_of_box` assumes it throughout `U`. -/
def nonsingular8 (z : Point) : Prop :=
  AnalyticAt ℝ (critical kernel8) z ∧ Function.Injective (fderiv ℝ (critical kernel8) z)

variable {x a b c : ℝ} {F G : ℝ → Point}

/-- A section is analytic across its ends. The equations hold as germs there. -/
structure Section8 (F : ℝ → Point) (a b : ℝ) : Prop where
  smooth : ∀ x ∈ Icc a b, AnalyticAt ℝ F x
  eqn : ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, critical kernel8 (F y) = axis8 y
  rank : ∀ x ∈ Icc a b, nonsingular8 (F x)

theorem nonsingular8.inverse {z : Point} (h : nonsingular8 z)
    (eq : critical kernel8 z = axis8 x) :
    ∃ R : ℝ → Point, AnalyticAt ℝ R x ∧ R x = z ∧
      (∀ᶠ y in 𝓝 x, critical kernel8 (R y) = axis8 y) ∧
      ∀ᶠ u in 𝓝 z, ∀ y, critical kernel8 u = axis8 y → u = R y := by
  let L := fderiv ℝ (critical kernel8) z
  have j := LinearMap.surjective_of_injective (f := L.toLinearMap) h.2
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h.2)
    (LinearMap.range_eq_top.mpr j)
  have d : HasStrictFDerivAt (critical kernel8) (E : Point →L[ℝ] Point) z :=
    h.1.hasStrictFDerivAt
  let e := d.toOpenPartialHomeomorph _
  have k : AnalyticAt ℝ e.symm (critical kernel8 z) :=
    e.analyticAt_symm' d.mem_toOpenPartialHomeomorph_source h.1 (i := E) rfl
  have l : AnalyticAt ℝ axis8 x := analyticAt_id.prod (analyticAt_const.prod analyticAt_const)
  refine ⟨e.symm ∘ axis8,k.comp_of_eq l eq.symm,?_,?_,?_⟩
  · rw [Function.comp_apply,← eq]
    exact d.localInverse_apply_image
  · have p := d.eventually_right_inverse
    rw [eq] at p
    exact l.continuousAt.eventually p
  filter_upwards [d.eventually_left_inverse] with u hu
  intro y hy
  rw [Function.comp_apply,← hy]
  exact hu.symm

/-- In an open `U` with `nonsingular8` throughout, existence over `[a,b]` and uniqueness near each parameter
suffice for a single analytic section. No continuity of chosen roots is assumed. -/
theorem section_of_box (U : Set Point) (op : IsOpen U)
    (roots : ∀ x ∈ Icc a b, ∃ z ∈ U, critical kernel8 z = axis8 x)
    (rank : ∀ z ∈ U, nonsingular8 z)
    (uniq : ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, ∀ u ∈ U, ∀ v ∈ U,
      critical kernel8 u = axis8 y → critical kernel8 v = axis8 y → u = v) :
    ∃ F, Section8 F a b ∧ ∀ x ∈ Icc a b, F x ∈ U := by
  classical
  let P := fun y z ↦ z ∈ U ∧ critical kernel8 z = axis8 y
  let f := fun y ↦ if e : ∃ z, P y z then e.choose else startPoint
  have get (y : ℝ) (e : ∃ z, P y z) : P y (f y) := by
    dsimp only [f]
    rw [dite_eq_left e]
    exact e.choose_spec
  have val (x : ℝ) (hx : x ∈ Icc a b) := get x (roots x hx)
  have localEq (x : ℝ) (hx : x ∈ Icc a b) :
      AnalyticAt ℝ f x ∧ ∀ᶠ y in 𝓝 x, critical kernel8 (f y) = axis8 y := by
    obtain ⟨R,r,atx,eq,_⟩ := (rank _ (val x hx).1).inverse (val x hx).2
    have inU := r.continuousAt.eventually (op.mem_nhds (atx.symm ▸ (val x hx).1))
    have same : R =ᶠ[𝓝 x] f := by
      filter_upwards [uniq x hx,inU,eq] with y un hr he
      have v := get y ⟨R y,hr,he⟩
      exact un _ hr _ v.1 he v.2
    refine ⟨r.congr same,?_⟩
    filter_upwards [same,eq] with y hy he
    rwa [← hy]
  exact ⟨f,⟨fun x hx ↦ (localEq x hx).1,fun x hx ↦ (localEq x hx).2,
    fun x hx ↦ rank _ (val x hx).1⟩,fun x hx ↦ (val x hx).1⟩

/-- Matching one boundary value determines the entire overlap germ. -/
theorem Section8.join (l : Section8 F a b) (r : Section8 G b c)
    (ab : a ≤ b) (bc : b ≤ c) (edge : F b = G b) :
    Section8 (fun y ↦ if y ≤ b then F y else G y) a c := by
  have lb := right_mem_Icc.mpr ab
  have rb := left_mem_Icc.mpr bc
  obtain ⟨R,_,_,_,inv⟩ := (l.rank b lb).inverse (l.eqn b lb).self_of_nhds
  have gr := (r.smooth b rb).continuousAt.tendsto
  rw [← edge] at gr
  have same : F =ᶠ[𝓝 b] G := by
    filter_upwards [(l.smooth b lb).continuousAt.eventually inv,gr.eventually inv,
      l.eqn b lb,r.eqn b rb] with y i j h k
    exact (i y h).trans (j y k).symm
  let H := fun y ↦ if y ≤ b then F y else G y
  have aux (x : ℝ) (hx : x ∈ Icc a c) :
      AnalyticAt ℝ H x ∧ (∀ᶠ y in 𝓝 x, critical kernel8 (H y) = axis8 y) ∧
        nonsingular8 (H x) := by
    have lift {J : ℝ → Point} {u v : ℝ} (j : Section8 J u v) (h : x ∈ Icc u v)
        (e : J =ᶠ[𝓝 x] H) :
        AnalyticAt ℝ H x ∧ (∀ᶠ y in 𝓝 x, critical kernel8 (H y) = axis8 y) ∧
          nonsingular8 (H x) := by
      refine ⟨(j.smooth x h).congr e,?_,e.eq_of_nhds ▸ j.rank x h⟩
      filter_upwards [e,j.eqn x h] with y hy he
      rwa [← hy]
    rcases lt_trichotomy x b with lt|eq|gt
    · apply lift l ⟨hx.1,lt.le⟩
      filter_upwards [gt_mem_nhds lt] with y hy
      exact (ite_eq_left (show y < b from hy).le).symm
    · subst x
      apply lift l lb
      filter_upwards [same] with y hy
      simp [H,hy]
    apply lift r ⟨gt.le,hx.2⟩
    filter_upwards [lt_mem_nhds gt] with y hy
    exact (ite_eq_right (show b < y from hy).not_ge).symm
  exact ⟨fun x h ↦ (aux x h).1,fun x h ↦ (aux x h).2.1,fun x h ↦ (aux x h).2.2⟩

end
end Domino.Motif.Eight
