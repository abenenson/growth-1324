module

public import Growth1324.Lower.Analytic.Turn.Station.KernelSupport

/-! # Size derivative bounds, rank and the stationary speed identity -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section


variable {x : Point}

theorem time_nn {f : Point → ℝ} (h : Base f) (hx : x ∈ rect) : 0 ≤ timeD f x := by
  have j : HasDerivAt (fun t ↦ (x.1,t,x.2.2)) (0,1,0) (T x) := by
    exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have d := (h.an x hx).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (T x) j rfl
  have t := time_mem hx
  have u := uniqueDiffOn_Icc (show (0:ℝ) < 9/50 by norm_num) _ t
  have sub (s : ℝ) (hs : s ∈ times) : (x.1,s,x.2.2) ∈ rect :=
    ⟨⟨hx.1.1,hs.1,hx.1.2.2⟩,hx.2.1,hs.2,hx.2.2.2⟩
  exact d.hasDerivWithinAt.nonneg_of_monotoneOn u.accPt
    (fun s hs r hr l ↦ h.mono (sub s hs) (sub r hr) ⟨le_rfl,l,le_rfl⟩)
/-- On `rect`, the size partial of `F` is at least `chosen.x`. -/
theorem Ft (hx : x ∈ rect) : chosen.x ≤ timeD F x := by
  have a := time_nn ordered_remainder.extra.1.base hx
  have s : HasFDerivAt S ds x := ds.hasFDerivAt
  have t : HasFDerivAt T dt' x := dt'.hasFDerivAt
  have j := ((((ordered_remainder.station hx).1.differentiableAt.hasFDerivAt).add s).sub
    (((t.mul_const chosen.ell).mul s).mul s)).sub (t.const_mul chosen.x)
  unfold timeD extraF at a
  erw [j.fderiv] at a
  simp [ds,dt'] at a
  have pos := mul_nonneg (lt_trans (by norm_num) ell_lower).le (sq_nonneg (S x))
  change chosen.x ≤ fderiv ℝ F x (0,1,0)
  linarith only [a,pos]
/-- On `rect`, the size partial of `G` is at least one. -/
theorem Gt (hx : x ∈ rect) : 1 ≤ timeD G x := by
  have a := time_nn ordered_remainder.extra.2.base hx
  have z : HasFDerivAt Y dy x := dy.hasFDerivAt
  have t : HasFDerivAt T dt' x := dt'.hasFDerivAt
  have j := (((ordered_remainder.station hx).2.1.differentiableAt.hasFDerivAt).add z).sub
    (t.mul z)
  unfold timeD extraG at a
  erw [j.fderiv] at a
  simp [dy,dt'] at a
  change 1 ≤ fderiv ℝ G x (0,1,0)
  exact le_trans (show 1 ≤ Y x from hx.1.2.2) a

/-- The derivative after eliminating the vertical variable. -/
def rate (x : Point) := timeD F x - part false F x * timeD G x / part false G x
/-- Under `PathChecks8`, the reduced size derivative is positive on `domain`. -/
theorem rate_pos (p : PathChecks8) (hx : x ∈ domain) : 0 < rate x := by
  have h := domain_rect hx
  have n := div_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (ordered_remainder.Fz h) (zero_le_one.trans (Gt h)))
    ((Gz_neg p hx).le.trans (by norm_num))
  exact sub_pos.mpr (n.trans_lt (x_pos.trans_le (Ft h)))

theorem linear (f : Point → ℝ) (x : Point) (a b c : ℝ) :
    fderiv ℝ f x (a,b,c) = a*part true f x + b*timeD f x + c*part false f x := by
  have e : ((a,b,c) : Point) = (a,0,c) + b • (0,1,0) := by ext <;> simp
  rw [e,map_add,fixed_linear,map_smul,smul_eq_mul,add_right_comm]
  rfl

theorem null_rows (hx : x ∈ rect) {a b c r : ℝ}
    (h : fderiv ℝ (critical kernel8) x (a,b,c) = (r,0,0)) :
    a = r ∧ a*part true F x + b*timeD F x + c*part false F x = 0 ∧
      a*part true G x + b*timeD G x + c*part false G x = 0 := by
  have s : HasFDerivAt S ds x := ds.hasFDerivAt
  obtain ⟨f,g,_⟩ := ordered_remainder.station hx
  have j := s.prodMk (f.differentiableAt.hasFDerivAt.prodMk g.differentiableAt.hasFDerivAt)
  unfold critical at h
  erw [j.fderiv] at h
  rw [← linear,← linear]
  exact ⟨(Prod.mk.inj h).1,Prod.mk.inj (Prod.mk.inj h).2⟩
/-- Under `PathChecks8` on `domain`, a variation with both residual derivatives zero satisfies `a*M x + b*rate x = 0`. -/
theorem eliminate_rate (p : PathChecks8) (hx : x ∈ domain) {a b c r : ℝ}
    (h : fderiv ℝ (critical kernel8) x (a,b,c) = (r,0,0)) :
    a*M x + b*rate x = 0 := by
  obtain ⟨_,f,g⟩ := null_rows (domain_rect hx) h
  have n : part false G x ≠ 0 := ((Gz_neg p hx).trans (by norm_num)).ne
  unfold M rate
  field_simp
  linear_combination part false G x * f - part false F x * g
/-- Under `PathChecks8`, the critical map is analytic with injective differential on `domain`. -/
theorem nonsingularRect8 (p : PathChecks8) (hx : x ∈ domain) : nonsingular8 x := by
  refine ⟨criticalAnalytic8 (domain_rect hx),?_⟩
  have ker (v : Point) (e : fderiv ℝ (critical kernel8) x v = 0) : v = 0 := by
    rcases v with ⟨a,b,c⟩
    change _ = ((0,0,0) : Point) at e
    obtain ⟨u,_,w⟩ := null_rows (domain_rect hx) e
    have q := eliminate_rate p hx e
    subst a
    rw [zero_mul,zero_add] at q
    have z := (mul_eq_zero.mp q).resolve_right (rate_pos p hx).ne'
    subst b
    rw [zero_mul,zero_mul,add_zero,zero_add] at w
    have k := (mul_eq_zero.mp w).resolve_right ((Gz_neg p hx).trans (by norm_num)).ne
    subst c
    rfl
  intro a b e
  exact sub_eq_zero.mp (ker (a-b) (by rw [map_sub,e,sub_self]))

end
end Domino.Motif.Eight.Station
