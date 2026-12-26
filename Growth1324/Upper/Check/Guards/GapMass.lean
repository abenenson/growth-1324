import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Growth1324.Upper.Prices.Payments

open Scan ScanToken Contour
namespace ExactGap

def Q : ℤ := 2^30
def A : ℤ := 424128020
def U : ℤ := 2^40
def alpha : ℚ := A / (Q : ℚ)
def y : ℚ := (1000 / 11999) / (alpha * (1 - alpha))

theorem constants : 0 < alpha ∧ alpha < 1 ∧ 0 < y ∧ (1-alpha)*y < 1 ∧
    alpha*(1-alpha)*y = 1000/11999 := by
  norm_num [y,alpha,A,Q]

theorem posQ : (0 : ℚ) < Q := by
  norm_num [Q]

theorem posU : (0 : ℚ) < U := by
  norm_num [U]

abbrev Weights := State → Fin 805306368
def num (q : Weights) (s : State) : ℤ := (q s).val

def bias (q : Weights) : Bias where
  q s := num q s / (Q : ℚ)
  lo := by
    intro s
    exact div_nonneg (by unfold num; positivity) posQ.le
  hi := by
    intro s
    apply (div_lt_one posQ).mpr
    have h : num q s < Q := by
      have := (q s).isLt
      change (↑(q s).val : ℤ) < 1073741824
      omega
    exact_mod_cast h

variable {n : ℕ} (e : Site ≃ Fin n) (q : Weights) (f : Fin n → ℤ)

/-- The zeroth level closes with the entire remaining mass. -/
def accum : ℕ → State → ℤ
  | 0, s => f (e (finish s))
  | k+1, s => (Q-num q s)*f (e (finish s))*Q^k + num q s * accum k (advance s)

def val (x : ℤ) : ℚ := x / (U : ℚ)^2
def raw (x : ℤ) : ℚ := x / (U : ℚ)^3

theorem act_scale (v : Fin n → ℚ) (a : ℚ) (r : Signed.Row (Fin n)) :
    Signed.act v (scale a r) = a * Signed.act v r := by
  induction r with
  | nil => simp [scale,Signed.act]
  | cons p r ih =>
    obtain ⟨j,w⟩ := p
    change a*w*v j + Signed.act v (scale a r) = a * (w*v j + Signed.act v r)
    rw [ih,mul_add,mul_assoc]

theorem accum_eq (k : ℕ) (s : State) :
    Signed.act (fun i ↦ raw (f i)) (edges (freeMachine e (bias q)) k s) =
      (accum e q f k s : ℚ) / ((Q : ℚ)^k * (U : ℚ)^3) := by
  have hq := posQ
  have hu := posU
  induction k generalizing s with
  | zero =>
    change 1 * raw (f (e (finish s))) + 0 = _
    rw [accum,pow_zero,one_mul,one_mul,add_zero]
    rfl
  | succ k ih =>
    change (1 - num q s / (Q : ℚ)) * raw (f (e (finish s))) +
      Signed.act (fun i ↦ raw (f i)) (scale (num q s / (Q : ℚ))
        (edges (freeMachine e (bias q)) k (advance s))) = _
    rw [act_scale,ih,accum,raw,pow_succ]
    push_cast
    field_simp
    ring

def stepOK (d t z : ℤ) : Bool :=
  decide (A * (U*d) * Q^10 + (Q-A) * t ≤ Q * Q^10 * z)

theorem step_sound (d t z : ℤ) (h : stepOK d t z = true) :
    alpha * val d + (1-alpha) * ((t : ℚ) / ((Q : ℚ)^10 * (U : ℚ)^3)) ≤ raw z := by
  have hq := posQ
  have hu := posU
  have h' : (A : ℚ) * (U * (d : ℚ)) * (Q : ℚ)^10 +
      ((Q : ℚ)-A) * t ≤ (Q : ℚ) * (Q : ℚ)^10 * z := by
    exact_mod_cast (of_decide_eq_true h : A * (U*d) * Q^10 + (Q-A) * t ≤ Q * Q^10 * z)
  unfold alpha val raw
  field_simp
  refine le_trans (le_of_eq ?_) (h'.trans (le_of_eq ?_)) <;> ring

theorem super (d : Fin n → ℤ)
    (h : ∀ i, stepOK (d i) (accum e q f 10 (init e i)) (f i) = true) :
    Signed.Super alpha (G e (bias q)) (fun i ↦ val (d i)) (fun i ↦ raw (f i)) := by
  intro i
  rw [Signed.step,G,accum_eq]
  exact step_sound _ _ _ (h i)

def price (h : ℤ) : ℚ := h / (U : ℚ)

theorem label_le {d h r : ℤ} (ok : U*d ≤ h*r) :
    val d ≤ price h * val r := by
  have hu := posU
  have h' : (U : ℚ)*d ≤ (h : ℚ)*r := by exact_mod_cast ok
  unfold val price
  field_simp
  refine le_trans (le_of_eq ?_) (h'.trans (le_of_eq ?_)) <;> ring

theorem bang_le {r : ℤ} (ok : U^2 ≤ r) : 1 ≤ val r := by
  apply (le_div_iff₀ (pow_pos posU 2)).mpr
  rw [one_mul]
  exact_mod_cast ok

theorem cap_le {z t h : ℤ} (a : z ≤ U*t) (b : t ≤ h*U) :
    raw z ≤ price h := by
  have hu := posU
  have c := a.trans (mul_le_mul_of_nonneg_left b (show 0 ≤ U by decide))
  have h' : (z : ℚ) ≤ (U : ℚ)*(h* (U : ℚ)) := by exact_mod_cast c
  unfold raw price
  field_simp
  refine le_trans (le_of_eq ?_) (h'.trans (le_of_eq ?_)) <;> ring

end ExactGap
