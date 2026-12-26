module

public import Growth1324.Lower.Analytic.Turn.Station.Comparisons

/-! # Positive elimination in the actual six-coordinate kernel -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section


variable (s t v q z c r a : ℝ)

/-- The free-source term of a non-unit coordinate. -/
def blend (t z c : ℝ) := z + chosen.x*t*c

/-- Cancellation in the simple solve, including the empty coordinate. -/
theorem simple_weight (h : simpleDen t v ≠ 0) :
    chosen.x * simpleQ t v z c + z =
      (chosen.x + blend t z c) * (simpleDen t v)⁻¹ := by
  rw [simpleQ]
  field_simp
  unfold blend simpleDen
  ring

/-- The unit contribution is isolated before any division. -/
theorem value_weight (h : simpleDen t v ≠ 0) :
    simpleQ t v z c = 1 + t*c + t*v*((chosen.x + blend t z c) * (simpleDen t v)⁻¹) := by
  rw [← simple_weight t v z c h,simpleQ]
  field_simp
  unfold simpleDen
  ring

/-- Rewrite the row ratio as a reciprocal when `simpleDen t v` is nonzero. -/
theorem row_ratio (h : simpleDen t v ≠ 0) :
    simpleDen t v / coupledDen t v q z =
      (1 - (t*q + t*v*t*(chosen.x*q+z) * (simpleDen t v)⁻¹))⁻¹ := by
  rw [← inv_div, coupledDen]
  congr 1
  rw [sub_div,mul_div_cancel_right₀ _ h,div_eq_mul_inv]
  ring

theorem col_ratio (h : 1-t*q ≠ 0) :
    (1-t*q) / coupledDen t v q z =
      (1 - (t*v*chosen.x + t*v*t*(chosen.x*q+z) * (1-t*q)⁻¹))⁻¹ := by
  rw [← inv_div,coupledDen]
  congr 1
  rw [sub_div,mul_div_cancel_left₀ _ h,div_eq_mul_inv,simpleDen]
  ring

/-- Keep the singleton together with its signed last correction. -/
theorem single_weight (b : ℝ) (h : coupledDen t v q b ≠ 0) :
    chosen.x * solveQ t v q b (t*v) (t*(v*z+c)) + z =
      ((1-t*q) / coupledDen t v q b) * blend t z c +
        t*v*t*(chosen.x*q+b)*(chosen.x + -z) * (coupledDen t v q b)⁻¹ := by
  rw [solveQ]
  field_simp
  unfold blend coupledDen simpleDen
  ring

/-- The extra term a is the singleton product in the double-leaf row. -/
theorem row_weight (b : ℝ) :
    solveA t v q b r (t*(a+v*z+c)) =
      (simpleDen t v / coupledDen t v q b) * (r + t*v*(-z)*chosen.x⁻¹) +
      t*v*(blend t z c*chosen.x⁻¹ + t*a) * (coupledDen t v q b)⁻¹ := by
  rw [solveA,div_eq_mul_inv,div_eq_mul_inv]
  unfold blend simpleDen
  have hx := x_pos.ne'
  field_simp
  ring

/-- Keep the actual point dependence, including the subtractions in recovered. -/
def remainder (x : Point) :=
  let s := x.1
  let t := x.2.1
  let z := x.2.2
  let Z := lastSix s t
  let C := wholeSix s t
  t*z*simpleQ t z Z.val C.val + t*chosen.leafExtra s*aL t (u t) z Z C +
    chosen.dt s t*aTree t (u t) z Z C + chosen.dll s t*aTwo t (u t) z Z C

theorem collect (f l g h : ℝ) :
    1 + t*(v*f) + chosen.dl s t*(l-t*v) + chosen.dt s t*(g-t*chosen.y*l) +
      chosen.dll s t*(h-t*l) - chosen.H s t*v =
    1-v + t*v + t*chosen.ell*s*v +
      (t*v*f + t*chosen.leafExtra s*l + chosen.dt s t*g + chosen.dll s t*h) := by
  unfold H dl
  ring

/-- A global identity, hence also a germ equality at all boundary points. -/
theorem decompose (x : Point) :
    kernel8 x = 1-x.2.2 + x.2.1*x.2.2 + x.2.1*chosen.ell*x.1*x.2.2 + remainder x := by
  exact collect x.1 x.2.1 x.2.2
    (simpleQ x.2.1 x.2.2 (lastSix x.1 x.2.1).val (wholeSix x.1 x.2.1).val)
    (aL x.2.1 (u x.2.1) x.2.2 (lastSix x.1 x.2.1) (wholeSix x.1 x.2.1))
    (aTree x.2.1 (u x.2.1) x.2.2 (lastSix x.1 x.2.1) (wholeSix x.1 x.2.1))
    (aTwo x.2.1 (u x.2.1) x.2.2 (lastSix x.1 x.2.1) (wholeSix x.1 x.2.1))

end
end Domino.Motif.Eight.Station
