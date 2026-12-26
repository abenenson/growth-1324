module

public import Growth1324.Lower.Finite.Units.PaddedStreams

/-! # Linear control of missed and excess marks

The mean square deviation grows linearly in the number of independent
units. A quadratic upper bound on the absolute deviation gives any
positive linear coefficient at the cost of a fixed additive constant.
-/
@[expose] public section
namespace Domino.Transport.Batch
open Finset Real Motif.Column Checker.Direct.Cuts.Jump
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] {w : Batch α ι} (hm : 0 < w.mean)

def spread (m : ℕ) (ε : ℝ) := ε*m + (w.source hm).variance / ε

theorem second_shift (z : ℝ) :
    ∑ a, w.p a * (z + ((w.word a).length - w.mean))^2 =
      z^2 + (w.source hm).variance := by
  have h : (∑ a, w.p a * ((w.word a).length - w.mean)) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,w.norm,one_mul]
    exact sub_self _
  have e (a : α) : w.p a * (z + ((w.word a).length - w.mean))^2 =
      w.p a * z^2 + (2*z) * (w.p a * ((w.word a).length - w.mean)) +
      w.p a * ((w.word a).length - w.mean)^2 := by ring
  simp only [e,sum_add_distrib,← sum_mul,← mul_sum,w.norm,h,mul_zero,add_zero,one_mul]
  rfl

theorem mean_square (m : ℕ) :
    (∑ v : Fin m → α, w.law v * (((w.tape v).length:ℝ) - m*w.mean)^2) =
      m * (w.source hm).variance := by
  induction m with
  | zero => simp [tape]
  | succ m ih =>
    rw [cons_sum,sum_comm]
    have e (a : α) (v : Fin m → α) :
        w.law (Fin.cons a v : Fin (m+1) → α) *
          (((w.tape (Fin.cons a v : Fin (m+1) → α)).length:ℝ) - (m+1:ℕ)*w.mean)^2 =
        w.law v * (w.p a * ((((w.tape v).length:ℝ) - m*w.mean) +
          ((w.word a).length - w.mean))^2) := by
      rw [law_cons,tape_cons,List.length_append]
      push_cast
      ring
    simp only [e,← mul_sum,second_shift hm]
    simp only [mul_add,sum_add_distrib,ih,← sum_mul,law_norm,
      one_mul,Nat.cast_add,Nat.cast_one,add_mul]

theorem deviation (m : ℕ) (hm' : 0 < m) {ε : ℝ} (he : 0 < ε) :
    (∑ v : Fin m → α, w.law v * |((w.tape v).length:ℝ) - m*w.mean|) ≤ spread hm m ε := by
  have t : 0 < ε*m := by positivity
  have point (x : ℝ) : |x| ≤ ε*m + x^2/(ε*m) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ t]
    nlinarith only [sq_nonneg (|x|-ε*m),sq_abs x,sq_nonneg x]
  have h := sum_le_sum (s := univ) fun (v : Fin m → α) _ ↦
    mul_le_mul_of_nonneg_left (point (((w.tape v).length:ℝ) - m*w.mean)) (w.law_nn v)
  simp only [mul_add,sum_add_distrib,← sum_mul,law_norm,one_mul,← mul_div_assoc,← sum_div,
    mean_square hm] at h
  refine h.trans_eq ?_
  rw [spread]
  congr 1
  field_simp

def allowance (m k : ℕ) (ε : ℝ) :=
  2*(w.source hm).cap + 2*(spread hm m ε + (m*w.mean-k))

theorem loss_mean (m k : ℕ) (hm' : 0 < m) {ε : ℝ} (he : 0 < ε)
    (hk : (k:ℝ) ≤ m*w.mean) :
    (∑ a : Delayed hm m, pm hm a * Checker.Direct.Cuts.Jump.loss (skip hm a) k (w.tape a.2)) ≤ allowance hm m k ε := by
  have point (a : Delayed hm m) : (Checker.Direct.Cuts.Jump.loss (skip hm a) k (w.tape a.2) : ℝ) ≤
      2*(w.source hm).cap + 2*(|((w.tape a.2).length:ℝ) - m*w.mean| + (m*w.mean-k)) := by
    have s : (skip hm a:ℝ) ≤ (w.source hm).cap := by
      exact_mod_cast (Nat.sub_le (w.source hm).cap a.1.val)
    have e := abs_sub_le ((w.tape a.2).length:ℝ) (m*w.mean) k
    rw [abs_of_nonneg (sub_nonneg.mpr hk)] at e
    linarith only [s,e,loss_le (w.tape a.2) (skip hm a) k]
  refine le_trans (sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (point a)
    ((stream hm m k).nonneg a)) ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,pm_total,one_mul,
    mul_left_comm (pm hm _) 2,← mul_sum]
  rw [delayed_avg hm (fun v ↦ |((w.tape v).length:ℝ) - m*w.mean|)]
  unfold allowance
  linarith only [deviation hm m hm' he]

end
end Domino.Transport.Batch
