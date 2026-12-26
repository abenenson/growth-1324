module

public import Growth1324.Lower.Finite.Pages.Shards.ShardFacts

/-! # One paid lane over the reals

This file needs no price table and no real kernel.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard
open Domino.Matched
open Axes (S)
noncomputable section

/-! ## The second factor of `D` -/

/-- The matched demand times `D*S*B*d` equals the rate times `expUp`. One `D` is explicit in the
rate. The other is the scale of `expUp`. -/
theorem rate_demand (o : Offer) (d i j : ℕ) :
    o.budget i*o.budget j*D*S*B*d * expUp (o.score i j) = o.demand i j*D*S*B*d := by
  rw [Offer.demand]
  ring

/-- For a reader whose exponential has no grid scale, the rate must carry both. The
column budget stays a plain factor and is never asked to be a multiple of `D`. -/
theorem paid_bulk (c : Column) (p : Page) (d k q s : ℕ) (z : ℤ) :
    Paid (p.rate d c k) q s z ↔
      ((c.budget*D*D*S*B*d : ℕ):ℝ) * (field p.budget 64 k : ℕ) * Real.exp ((z:ℝ)/D) + q ≤ s := by
  have e : ((p.rate d c k : ℕ):ℝ) * D =
      ((c.budget*D*D*S*B*d : ℕ):ℝ) * (field p.budget 64 k : ℕ) := by
    rw [Page.rate]
    push_cast
    ring
  rw [Paid,e]

/-! ## Division by the common scale -/

theorem scale_pos {d : ℕ} (hd : 0 < d) : (0:ℝ) < ((D^4*S*B*d : ℕ):ℝ) := by
  have h : 0 < D^4*S*B := by norm_num [D,S,B]
  exact Nat.cast_pos.mpr (Nat.mul_pos h hd)

/-- Division by the common scale. `hd` says that the scale is positive, and the proof needs
it. -/
theorem lane_real {b c d q s : ℕ} {z : ℤ} {P : ℝ} (hd : 0 < d)
    (paid : Paid (b*c*D*S*B*d) q s z)
    (encl : (s:ℝ) - q ≤ P * ((D^4*S*B*d : ℕ):ℝ)) :
    (b:ℝ)/D * ((c:ℝ)/D) * Real.exp ((z:ℝ)/D) ≤ P := by
  have hb : (b:ℝ)/D*D = b := div_mul_cancel₀ _ D_pos.ne'
  have hc : (c:ℝ)/D*D = c := div_mul_cancel₀ _ D_pos.ne'
  have e : (b:ℝ)/D * ((c:ℝ)/D) * Real.exp ((z:ℝ)/D) * ((D^4*S*B*d : ℕ):ℝ) =
      ((b*c*D*S*B*d : ℕ):ℝ) * D * Real.exp ((z:ℝ)/D) := by
    calc
      _ = ((b:ℝ)/D*D) * ((c:ℝ)/D*D) * D^2*S*B*d * Real.exp ((z:ℝ)/D) := by push_cast; ring
      _ = _ := by rw [hb,hc]; push_cast; ring
  refine le_of_mul_le_mul_right ?_ (scale_pos hd)
  rw [e]
  unfold Paid at paid
  linarith

end
end Domino.Shard
