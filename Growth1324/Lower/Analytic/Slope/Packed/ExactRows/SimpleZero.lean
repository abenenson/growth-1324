module

public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.SiteConstants

/-! # The simple zero of the red divisor, and the anchor of an exact label

At a simple zero of the red divisor, cancel its linear factor and multiply by the inverse cofactor. Shifting moves each
coefficient down by one place, so one order is lost. The anchor is `J W / cs` there. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

theorem tay_line (s : ℝ) (i : ℕ) : tay (fun y ↦ y-s) s i = if i = 1 then 1 else 0 := by
  match i with
  | 0 => simp [tay_zero]
  | 1 => simp [tay,iteratedDeriv_one]
  | i+2 =>
    have d : deriv (fun y : ℝ ↦ y-s) = fun _ ↦ 1 := by
      funext y
      simp
    simp [tay,iteratedDeriv_succ',d,iteratedDeriv_const]

/-- A factor `y - s` moves every coefficient up by one place. -/
theorem tay_factor {h : ℝ → ℝ} {s : ℝ} (a : AnalyticAt ℝ h s) (k : ℕ) :
    tay (fun y ↦ (y-s)*h y) s (k+1) = tay h s k := by
  have l : AnalyticAt ℝ (fun y ↦ y-s) s := analyticAt_id.sub analyticAt_const
  have e := tay_mul l a (k+1)
  rw [upTo_real,Finset.sum_eq_single 1] at e
  · rw [tay_line,ite_eq_left rfl,one_mul,Nat.add_sub_cancel] at e
    exact e
  · intro i _ hi
    rw [tay_line,ite_eq_right hi,zero_mul]
  intro h
  exact (h (Finset.mem_range.mpr (by omega))).elim

section Root
variable (P : PackLaws) {n m : ℕ} {s : ℝ} {z : Kit} (Z : KitRel n s z) (hs : s ∈ Ioo 0 actual.marker)
include P Z hs

/-- One order is lost. `q` is the red divisor without its simple zero. -/
theorem zero_rel (le : m+1 ≤ n) {q : ℝ → ℝ} (an : AnalyticAt ℝ q s) (nz : q s ≠ 0)
    (e : ∀ᶠ y in 𝓝 s, redDiv τ y = (y-s)*q y) {inv : Pk} (hi : Rel n m s inv fun y ↦ (q y)⁻¹)
    {k : Option ℕ} {u : Forest} {W : V6} {b : Pk} {r : ℝ}
    (hW : VecRel (Rel n (m+1) s) W (lift fun y ↦ stateW k false u y τ))
    (hb : Rel 1 1 r b fun _ ↦ anchored k false u τ) :
    Rel n m s (valueAtZero z inv (z.J W) b) fun y ↦ (stateA k false u y τ).val := by
  have v : AnalyticAt ℝ (fun y ↦ (stateA k false u y τ).val) s :=
    (actual.cert.turn.end_six actual.cert.off hs le_rfl (label_bound k false u)).val
  have a : AnalyticAt ℝ (fun y ↦ q y*(stateA k false u y τ).val) s := an.mul v
  have p : Rel n (m+1) s (z.rest (z.J W) b) fun y ↦ (y-s)*(q y*(stateA k false u y τ).val) := by
    refine P.congr (residual_rel P Z le hs hW hb) ?_
    filter_upwards [e] with y hy
    rw [hy,mul_assoc]
  have t := P.shift le p a fun j _ ↦ (tay_factor a j).symm
  have w := P.tight (P.mul Z.small (Nat.le_of_succ_le le) (P.tight t) hi)
  unfold valueAtZero
  rw [Pk.strict_eq,Z.p]
  refine P.congr w ?_
  filter_upwards [an.continuousAt.eventually_ne nz] with y hy
  change q y*(stateA k false u y τ).val*(q y)⁻¹ = _
  rw [mul_comm (q y)]
  exact mul_inv_cancel_right₀ hy _
end Root

/-- The anchor of an exact label from the value of `J W` at the red root. -/
theorem mark_rel (P : PackLaws) {n m : ℕ} {z : Kit} (Z : KitRel n redAt z) (pos : 0 < m) (le : m ≤ n)
    {k : Option ℕ} {u : Forest} {W : V6}
    (hW : VecRel (Rel n m redAt) W (lift fun y ↦ stateW k false u y τ)) :
    Rel 1 1 redAt (markOf (par 1) z (z.J W)) fun _ ↦ anchored k false u τ := by
  have h := P.head pos le (J_rel P Z le hW) redAt
  have r := P.mul (n := 1) (by norm_num) le_rfl h Z.ics
  unfold markOf
  rw [Pk.strict_eq]
  refine P.congr r (.of_eq (funext fun _ ↦ ?_))
  rw [show anchored k false u τ = _ from actual.cert.turn.end_exact actual.cert.off k u]
  change chosen.J redAt τ (stateW k false u redAt τ)*(1/chosen.cs redAt τ) = _
  exact mul_one_div _ _

end
end Domino.Motif.Eight.Arith.Pack
