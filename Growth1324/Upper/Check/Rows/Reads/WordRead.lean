import Growth1324.Upper.Check.Rows.Reads.ScalarRead

open Assembly Coefficient Packed BlockZ
namespace ReadZ

/-- The strict envelope applies even outside the image of pick. -/
def room {J : Type} [Fintype J] (t h : ℕ) (cap : J → ℤ) (wc : ℤ)
    (A : J → FreeRound.Vec) :=
  decide (∀ i, bound cap (fun j => A j i) + wc * base h < base (t+1))

def residual (h : ℕ) (v w : FreeRound.Vec) : FreeRound.Vec :=
  fun i => v i - w i * base h

theorem difference (t h k : ℕ) (v w : FreeRound.Vec) :
    pack (t+1) k (fun i => v (index i)) - base h * pack (t+1) k (fun i => w (index i)) =
    pack (t+1) k (fun i => residual h v w (index i)) := by
  rw [sub_eq_add_neg,← neg_mul,← pack_mul,← pack_add]
  apply pack_eq
  intro i _
  simp [residual,sub_eq_add_neg,mul_comm]

theorem whole {t h : ℕ} {v w : FreeRound.Vec}
    (fit : ∀ i, |residual h v w i| < base (t+1)) :
    word t v - base h * word t w = 0 ↔ ∀ i, v i = w i * base h := by
  unfold word
  rw [difference,zeroTest (fun i _ => fit (index i))]
  constructor
  · intro e i
    simpa [residual,index,i.isLt,sub_eq_zero] using e i.val i.isLt
  intro e i _
  exact sub_eq_zero.mpr (e _)

variable {J : Type} [Fintype J] {t h : ℕ} {x cap c : J → ℤ} {wc : ℤ}
    {A : J → FreeRound.Vec} {w : FreeRound.Vec}

theorem envelope (hr : room t h cap wc A = true) (hx : ∀ j, |x j| ≤ cap j)
    (hw : ∀ i, |w i| ≤ wc) (i : Field) :
    |residual h (lin x A) w i| < base (t+1) := by
  unfold room at hr
  rw [decide_eq_true_eq] at hr
  apply lt_of_le_of_lt _ (hr i)
  apply (abs_sub _ _).trans
  refine add_le_add (dotBound hx (fun j => A j i)) ?_
  rw [abs_mul,abs_of_pos (base_pos _)]
  exact mul_le_mul_of_nonneg_right (hw i) (base_pos _).le

theorem wordSpec (hc : colOK t c A = true) (hr : room t h cap wc A = true)
    (hx : ∀ j, |x j| ≤ cap j) (hw : ∀ i, |w i| ≤ wc) :
    dot x c - base h * word t w = 0 ↔ ∀ i, lin x A i = w i * base h := by
  have hp : dot x c = word t (lin x A) := by
    rw [show c = fun j => word t (A j) from funext (of_decide_eq_true hc)]
    exact dotSpec (t+1) 26 x (fun j i => A j (index i))
  rw [hp]
  exact whole (envelope hr hx hw)

end ReadZ
