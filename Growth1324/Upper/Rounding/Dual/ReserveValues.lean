import Growth1324.Upper.Rounding.Dual.DualRows

noncomputable section
namespace Folded
open Finset

variable {n : ℕ} {K : Type}

/-- Value just before position t. Zero to the left of the first reserve. -/
def before (x : Vec (Fin n × K)) (k : K) : ℕ → ℝ
  | 0 => 0
  | t+1 => if h : t < n then x (⟨t,h⟩,k) else 0

def diff (x : Vec (Fin n × K)) (j : Fin n × K) :=
  x j - before x j.2 j.1.val

theorem first (x : Vec (Fin (n+1) × K)) (k : K) : diff x (0,k) = x (0,k) := by
  exact sub_zero _

theorem next (x : Vec (Fin (n+1) × K)) (k : K) (r : Fin n) :
    diff x (r.succ,k) = x (r.succ,k) - x (r.castSucc,k) := by
  simp [diff, before, r.isLt.trans (Nat.lt_succ_self n)]
  rfl

variable [DecidableEq K]

def tails : Mat (Fin n × K) (Fin n × K) := fun i j =>
  if i.2 = j.2 then (if i.1.val ≤ j.1.val then 1 else 0) else 0

variable [Fintype K]

theorem tail_formula (z : Vec (Fin n × K)) (r : Fin n) (k : K) :
    mv tails z (r,k) = ∑ t : Fin n, if r.val ≤ t.val then z (t,k) else 0 := by
  unfold mv dot
  rw [Fintype.sum_prod_type]
  simp [tails, ite_mul]

theorem telescope (f : ℕ → ℝ) (r : Fin n) :
    (∑ t : Fin n, if t.val ≤ r.val then f (t.val+1) - f t.val else 0) =
      f (r.val+1) - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ r.val then f (i+1) - f i else 0),
    ← sum_filter]
  have h : (range n).filter (fun i => i ≤ r.val) = range (r.val+1) := by
    ext t
    simp only [mem_filter, mem_range]
    omega
  rw [h, sum_range_sub]

theorem recover (x : Vec (Fin n × K)) : mv (tr tails) (diff x) = x := by
  funext ⟨r,k⟩
  unfold mv dot
  rw [Fintype.sum_prod_type]
  simp only [tr, tails, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  have step (t : Fin n) : before x k (t.val+1) = x (t,k) := by
    simp [before]
  simpa only [diff, step, show before x k 0 = 0 from rfl, sub_zero] using telescope (before x k) r

def reserve (n : ℕ) (K : Type) [Fintype K] [DecidableEq K] : Difference (Fin n × K) :=
  ⟨diff, tails, recover⟩

theorem tail_cancel (z x : Vec (Fin n × K)) :
    dot (mv tails z) (diff x) = dot z x := by
  exact cancel (reserve n K) z x

theorem free_cancel {J : Type} [Fintype J] [DecidableEq J] (z x : Vec J) :
    dot (mv free.back z) (free.delta x) = dot z x := by
  exact cancel free z x

theorem scaled_guard {J : Type} (a b : Vec J) {s : ℝ} (hs : 0 < s)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (h : ∀ j, s^2 ≤ a j * b j) :
    Guard (fun j => a j / s) (fun j => b j / s) := by
  refine ⟨fun j => div_pos (ha j) hs, fun j => div_pos (hb j) hs, fun j => ?_⟩
  rw [div_mul_div_comm, ← sq, le_div_iff₀ (pow_pos hs 2), one_mul]
  exact h j

end Folded
