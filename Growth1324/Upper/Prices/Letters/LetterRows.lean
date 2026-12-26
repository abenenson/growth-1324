import Growth1324.Upper.Prices.Letters.Cancellation

open Contour Scan RootBinding
noncomputable section
namespace Charge

def c (b : Bias) := 1 - b.q (enter start)

def val (H : Graph.Word → ℚ) (s : Stack) := H (bits (child s))

/-- One rational inequality for each applicable branch. The states are
reachable in the supplied contour, with no restriction to gap boundaries. -/
structure Tests (b : Bias) (H : Graph.Word → ℚ) (g : Stack → ℚ) (y : ℚ) : Prop where
  positive : 0 < y
  unit : g [] = 1
  pos : ∀ i : State, 0 < g i.val
  close : ∀ i : State, i.val ≠ [] → g (C i.val) ≤ (1-b.q i) * g i.val
  ordinary : ∀ i : State, expire i.val = none →
    y * val H (O i.val) * g (O i.val) ≤ b.q i * val H i.val * g i.val
  expiring : ∀ (i : State) w, expire i.val = some w →
    y * H (bits w) * val H (O i.val) * g (O i.val) ≤
      c b * b.q i * val H i.val * g i.val

def potential (b : Bias) (H : Graph.Word → ℚ) (g : Stack → ℚ) (s : Stack) :=
  (c b : ℝ)^s.length * height H (child s) * g s / paid (rate (height H)) s

theorem cPos (b : Bias) : 0 < (c b : ℝ) := by
  exact Rat.cast_pos.mpr (sub_pos.mpr (b.hi _))

theorem openAlgebra {o t A u v i j L M q : ℝ} (l : 0 < L) (m : 0 < M)
    (e : t * L = A * M) (z : o * A * u * j ≤ q * v * i) :
    o * t * (u * j / M) ≤ q * (v * i / L) := by
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ m l]
  calc
    _ = o * (t * L) * u * j := by ac_rfl
    _ = o * A * u * j * M := by rw [e]; ac_rfl
    _ ≤ _ := (mul_le_mul_of_nonneg_right z m.le).trans (le_of_eq (by ac_rfl))

theorem closeAlgebra {d t u v i j L M q : ℝ} (l : 0 < L) (m : 0 < M)
    (a : 0 < d) (p : 0 < v) (e : t * u * L = v * M) (z : j ≤ q * i) :
    d * t * (u * j / M) ≤ q * (d * v * i / L) := by
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ m l]
  calc
    _ = d * (t * u * L) * j := by ac_rfl
    _ = d * v * M * j := by rw [e]; ac_rfl
    _ ≤ _ := (mul_le_mul_of_nonneg_left z (mul_pos (mul_pos a p) m).le).trans
      (le_of_eq (by ac_rfl))

variable {b : Bias} {H : Graph.Word → ℚ} {g : Stack → ℚ} {y : ℚ}
  (hp : Prices (height H)) (one : height H [] = 1) (t : Tests b H g y)

include hp t

theorem up (i : State) :
    0 < toll (rate (height H)) i.val true ∧
    (y : ℝ) / c b * toll (rate (height H)) i.val true * potential b H g (O i.val) ≤
      (b.q i : ℝ) * potential b H g i.val := by
  have a := paidPos hp i.property
  have d := paidPos hp (Reach.up i.property)
  have p := cPos b
  have z := pow_nonneg p.le i.val.length
  have eq : (y : ℝ) / c b * c b = y := div_mul_cancel₀ _ p.ne'
  unfold potential
  cases f : expire i.val with
  | none =>
    obtain ⟨u,h,w⟩ := fresh (v := rate (height H)) i.property f
    have l : toll (rate (height H)) i.val true * paid (rate (height H)) i.val =
        1 * paid (rate (height H)) (O i.val) := by rw [w,u]
    refine ⟨u.symm ▸ zero_lt_one,openAlgebra a d l ?_⟩
    have row := Rat.cast_le (K := ℝ) |>.mpr (t.ordinary i f)
    simp only [Rat.cast_mul] at row
    change (y : ℝ) * height H (child (O i.val)) * _ ≤
      (b.q i : ℝ) * height H (child i.val) * _ at row
    rw [h,pow_succ,mul_one]
    have u' := mul_le_mul_of_nonneg_left row z
    rw [← eq] at u'
    refine le_trans (le_of_eq ?_) (u'.trans (le_of_eq ?_)) <;> ring
  | some w =>
    obtain ⟨h,u,l⟩ := lapse hp i.property f
    refine ⟨u,openAlgebra a d l ?_⟩
    have row := Rat.cast_le (K := ℝ) |>.mpr (t.expiring i w f)
    simp only [Rat.cast_mul] at row
    change (y : ℝ) * height H w * height H (child (O i.val)) * _ ≤
      (c b : ℝ) * b.q i * height H (child i.val) * _ at row
    rw [h]
    apply (mul_le_mul_iff_right₀ p).mp
    have u' := mul_le_mul_of_nonneg_left row z
    rw [← eq] at u'
    refine le_trans (le_of_eq ?_) (u'.trans (le_of_eq ?_)) <;> ring

include one

theorem down (i : State) :
    0 < toll (rate (height H)) i.val false ∧
    (c b : ℝ) * toll (rate (height H)) i.val false * potential b H g (C i.val) ≤
      ((1-b.q i : ℚ) : ℝ) * potential b H g i.val := by
  by_cases ne : i.val = []
  · have q : i = enter start := Subtype.ext ne
    subst i
    change 0 < (1 : ℝ) ∧ (c b : ℝ) * 1 * potential b H g [] ≤
      (c b : ℝ) * potential b H g []
    exact ⟨zero_lt_one,by rw [mul_one]⟩
  obtain ⟨dep,p,e⟩ := discharge hp one i.property ne
  refine ⟨p,?_⟩
  have row := Rat.cast_le (K := ℝ) |>.mpr (t.close i ne)
  rw [Rat.cast_mul] at row
  unfold potential
  rw [dep,pow_succ',mul_assoc (c b : ℝ) ((c b : ℝ)^_) (height H _)]
  refine closeAlgebra (paidPos hp i.property) (paidPos hp (.down i.property)) (cPos b)
    (mul_pos (pow_pos (cPos b) _) (heightPos hp i.property)) ?_ row
  rw [mul_assoc _ (height H _) (paid _ _),← e]
  ac_rfl
/-- Positive code prices with unit empty price and the rational tests give the next-letter inequalities for the stated potential. -/
theorem rows :
    LocalLaw b (rate (height H)) ((y : ℝ) / c b) (c b) (potential b H g) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [potential,show child [] = [] from rfl,one,t.unit,exactPaid View.nil]
    simp
  · intro i
    exact div_pos (mul_pos (mul_pos (pow_pos (cPos b) _) (heightPos hp i.property))
      (Rat.cast_pos.mpr (t.pos i))) (paidPos hp i.property)
  · intro i a
    cases a
    · exact (mul_pos (cPos b) (down hp one t i).1).le
    exact (mul_pos (div_pos (Rat.cast_pos.mpr t.positive) (cPos b)) (up hp t i).1).le
  intro i a
  cases a
  · exact (down hp one t i).2
  exact (up hp t i).2

end Charge
