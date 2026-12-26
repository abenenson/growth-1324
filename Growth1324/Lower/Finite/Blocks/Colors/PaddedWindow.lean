module

public import Growth1324.Lower.Finite.Blocks.Colors.KeptWindow

/-! # Keeping all real matches in a padded window

If the last position in one stream is absent, the opposite first
position is unmatched. Shorten the window on that end and repeat.
Only real pairs contribute a score. This avoids conditioning on a
joint event across the entire stack.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset Real
noncomputable section

variable {ι : Type} (B : Prices ι) (u v : List ι)

def missed (d k : ℕ) (w : List ι) := d+k-w.length

def loss (d k : ℕ) (w : List ι) := w.length-k + 2*missed d k w

theorem shorten_left (d e k : ℕ) (h : u.length ≤ d+k) :
    windowScore B d e (k+1) u v = windowScore B d (e+1) k u v := by
  have z (j : ℕ) : scoreAt B u v (d+k) j = 0 := by
    simp [scoreAt,List.getElem?_eq_none h]
  rw [windowScore,sum_range_succ,z,add_zero,windowScore]
  refine sum_congr rfl fun i hi ↦ ?_
  have := mem_range.mp hi
  rw [show e + (k+1-1-i) = e+1+(k-1-i) by omega]

theorem shorten_right (d e k : ℕ) (h : v.length ≤ e+k) :
    windowScore B d e (k+1) u v = windowScore B (d+1) e k u v := by
  have z (i : ℕ) : scoreAt B u v i (e+k) = 0 := by
    unfold scoreAt
    rw [List.getElem?_eq_none h]
    cases u[i]? <;> rfl
  rw [windowScore,sum_range_succ',Nat.add_sub_cancel,Nat.sub_zero,z,add_zero,windowScore]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show d+(i+1) = d+1+i by omega,show k-(i+1) = k-1-i by omega]

theorem trim {σ : ℝ} (hs : 0 ≤ σ) (hs' : σ ≤ 1) (d e k : ℕ) :
    σ^(loss d k u + loss e k v) * exp (windowScore B d e k u v) ≤ markValue B σ u v := by
  have go (d e k : ℕ) (hu : d+k ≤ u.length) (hv : e+k ≤ v.length) :
      σ^(loss d k u + loss e k v) * exp (windowScore B d e k u v) ≤ markValue B σ u v :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs hs' (by unfold loss; omega))
      (exp_pos _).le).trans (markValue_ge B hs d e k u v hu hv)
  induction k generalizing d e with
  | zero =>
    refine le_trans ?_ (go 0 0 0 (by omega) (by omega))
    simp only [windowScore,sum_range_zero,exp_zero,mul_one]
    exact pow_le_pow_of_le_one hs hs' (by unfold loss missed; omega)
  | succ k ih =>
    by_cases l : u.length ≤ d+k
    · rw [shorten_left B u v _ _ _ l]
      refine le_trans ?_ (ih d (e+1))
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hs hs' (by unfold loss missed; omega)) (exp_pos _).le
    by_cases r : v.length ≤ e+k
    · rw [shorten_right B u v _ _ _ r]
      refine le_trans ?_ (ih (d+1) e)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hs hs' (by unfold loss missed; omega)) (exp_pos _).le
    exact go d e _ (by omega) (by omega)
/-- The loss is at most twice the delay plus twice the absolute difference between word and window lengths. -/
theorem loss_le (d k : ℕ) :
    (loss d k u : ℝ) ≤ 2*d + 2*|(u.length:ℝ)-k| := by
  by_cases h : k ≤ u.length
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    have e : loss d k u + 2*k ≤ 2*d + 2*u.length := by unfold loss missed; omega
    have w : (loss d k u : ℝ) + 2*k ≤ 2*d + 2*u.length := by exact_mod_cast e
    linarith only [w]
  rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge h))]
  have e : loss d k u + 2*u.length ≤ 2*d + 2*k := by unfold loss missed; omega
  have w : (loss d k u : ℝ) + 2*u.length ≤ 2*d + 2*k := by exact_mod_cast e
  linarith only [w]

theorem trim_log {σ : ℝ} (hs : 0 < σ) (hs' : σ ≤ 1) (d e k : ℕ) :
    windowScore B d e k u v + ((loss d k u:ℝ) + loss e k v) * log σ ≤
    log (markValue B σ u v) := by
  have h := log_le_log (by positivity) (trim B u v hs.le hs' d e k)
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow,Nat.cast_add,add_comm] at h
  exact h

end
end Domino.Checker.Direct.Cuts.Jump
