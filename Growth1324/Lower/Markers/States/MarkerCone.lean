module

public import Growth1324.Lower.Markers.Divisors.ResponseComparisons
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
namespace Domino.Motif.Eight
open Weights Forest Set
noncomputable section

structure MarkerK (I : Set ℝ) (f : ℝ → ℝ) : Prop where
  nn : ∀ x ∈ I, 0 ≤ f x
  mono : MonotoneOn f I
  cv : ConvexOn ℝ I f

variable {I B : Set ℝ} {f g : ℝ → ℝ}

theorem MarkerK.const (h : Convex ℝ I) {c : ℝ} (hc : 0 ≤ c) :
    MarkerK I (fun _ ↦ c) :=
  ⟨fun _ _ ↦ hc,fun _ _ _ _ _ ↦ le_rfl,convexOn_const c h⟩

theorem MarkerK.coord (h : Convex ℝ I) (i : I ⊆ Ici 0) : MarkerK I (fun x ↦ x) :=
  ⟨fun _ hx ↦ i hx,fun _ _ _ _ e ↦ e,convexOn_id h⟩

theorem MarkerK.restrict (hf : MarkerK I f) (s : B ⊆ I) (h : Convex ℝ B) : MarkerK B f :=
  ⟨fun x hx ↦ hf.nn x (s hx),hf.mono.mono s,hf.cv.subset s h⟩

theorem MarkerK.congr (hf : MarkerK I f) (he : EqOn f g I) : MarkerK I g :=
  ⟨fun x hx ↦ (he hx) ▸ hf.nn x hx,
    fun _ hx _ hy e ↦ (he hx).ge.trans ((hf.mono hx hy e).trans (he hy).le),hf.cv.congr he⟩

theorem MarkerK.add (hf : MarkerK I f) (hg : MarkerK I g) :
    MarkerK I (fun x ↦ f x + g x) :=
  ⟨fun x hx ↦ add_nonneg (hf.nn x hx) (hg.nn x hx),
    fun _ hx _ hy e ↦ add_le_add (hf.mono hx hy e) (hg.mono hx hy e),hf.cv.add hg.cv⟩

theorem MarkerK.mul (hf : MarkerK I f) (hg : MarkerK I g) :
    MarkerK I (fun x ↦ f x * g x) := by
  refine ⟨fun x hx ↦ mul_nonneg (hf.nn x hx) (hg.nn x hx),
    fun x hx y hy e ↦ mul_le_mul (hf.mono hx hy e) (hg.mono hx hy e)
      (hg.nn x hx) (hf.nn y hy),hf.cv.1,?_⟩
  intro x hx y hy a b ha hb hab
  have pos : 0 ≤ (f x-f y)*(g x-g y) := by
    rcases le_total x y with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf.mono hx hy h))
        (sub_nonpos.mpr (hg.mono hx hy h))
    exact mul_nonneg (sub_nonneg.mpr (hf.mono hy hx h)) (sub_nonneg.mpr (hg.mono hy hx h))
  refine (mul_le_mul (hf.cv.2 hx hy ha hb hab) (hg.cv.2 hx hy ha hb hab)
    (hg.nn _ (hf.cv.1 hx hy ha hb hab)) (add_nonneg (mul_nonneg ha (hf.nn _ hx))
      (mul_nonneg hb (hf.nn _ hy)))).trans ?_
  simp only [smul_eq_mul]
  linear_combination a*b*pos + (a*f x*g x+b*f y*g y)*hab

theorem reciprocal_strict : StrictConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ 1/x) := by
  apply strictConvexOn_of_slope_strict_mono_adjacent (convex_Ioi _)
  intro x y z hx hz hxy hyz
  have X : 0 < x := hx
  have Y := X.trans hxy
  have Z : 0 < z := hz
  have diff {u v : ℝ} (p : 0 < u) (q : 0 < v) (e : u < v) :
      (1/v-1/u)/(v-u) = -(1/(u*v)) := by
    have := sub_pos.mpr e
    field_simp
    ring
  rw [diff X Y hxy,diff Y Z hyz,neg_lt_neg_iff]
  exact one_div_lt_one_div_of_lt (by positivity) (by rw [mul_comm y z]; exact mul_lt_mul_of_pos_right (hxy.trans hyz) Y)

theorem MarkerK.geom (hf : MarkerK I f) (h : ∀ x ∈ I, 0 < 1-f x) :
    MarkerK I (fun x ↦ 1/(1-f x)) := by
  refine ⟨fun x hx ↦ (one_div_pos.mpr (h x hx)).le,
    fun x hx y hy e ↦ one_div_le_one_div_of_le (h y hy)
      (sub_le_sub_left (hf.mono hx hy e) _),hf.cv.1,?_⟩
  intro x hx y hy a b ha hb hab
  have k := reciprocal_strict.convexOn.2 (show 1-f x ∈ Ioi 0 from h x hx)
    (show 1-f y ∈ Ioi 0 from h y hy) ha hb hab
  refine le_trans (one_div_le_one_div_of_le (reciprocal_strict.1
    (show 1-f x ∈ Ioi 0 from h x hx) (show 1-f y ∈ Ioi 0 from h y hy) ha hb hab) ?_) k
  have m := hf.cv.2 hx hy ha hb hab
  simp only [smul_eq_mul] at m ⊢
  linarith only [m,hab]

theorem marker_factor_K (u : Forest) : MarkerK (Ici 0) (fun s ↦ chosen.factor s u) :=
  (MarkerK.const (convex_Ici _) zero_le_one).add
    ((MarkerK.const (convex_Ici _) (slope u).le).mul (MarkerK.coord (convex_Ici _) Subset.rfl))

theorem marker_K (R : Forest) : MarkerK (Ici 0) (fun s ↦ chosen.marker s R) := by
  induction R with
  | nil => exact MarkerK.const (convex_Ici _) zero_le_one
  | node u f _ ih => exact (marker_factor_K u).mul ih

theorem strip_K (r R : Forest) : MarkerK (Ici 0) (fun s ↦ chosen.strip s r R) := by
  induction R with
  | nil => exact MarkerK.const (convex_Ici _) le_rfl
  | node u f _ ih =>
    have h : 0 ≤ iso r (node u f) := by unfold iso; split <;> norm_num
    exact (MarkerK.const (convex_Ici _) h).add ((marker_factor_K u).mul ih)

end
end Domino.Motif.Eight
