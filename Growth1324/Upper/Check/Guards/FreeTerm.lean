import Growth1324.Upper.Check.Guards.GapMass

open ExactGap
namespace FreeRound

abbrev Vec := Fin 26 → ℤ
def dot (v φ : Vec) : ℤ := ∑ j, v j * φ j

def ce (x : ℤ) := (x + U - 1) / U
def near (x : ℤ) := (x + U/2) / U

def rounded (v : Vec) (bf : ℤ) : Vec := fun j ↦
  if j = 0 then ce (v j) + bf else if j.val < 20 then near (v j) else ce (v j)

/-- In numerator units, `basisOK` requires the constant correction to cover the errors in fields 1 through 19. -/
def error (φ : Vec) (bf : ℤ) (j : Fin 26) : ℤ :=
  if j = 0 then -(U * bf * φ j) else if j.val < 20 then U/2 * |φ j| else 0

def basisOK (φ : Vec) (bf : ℤ) : Bool :=
  decide (φ 0 = U ∧ (∀ j : Fin 26, 20 ≤ j.val → 0 ≤ φ j) ∧ (∑ j, error φ bf j) ≤ 0)

theorem ceil_bounds (x : ℤ) : x ≤ U * ce x ∧ U * ce x < x + U := by
  change x ≤ 1099511627776 * ((x + 1099511627776 - 1) / 1099511627776) ∧
    1099511627776 * ((x + 1099511627776 - 1) / 1099511627776) < x + 1099511627776
  omega

theorem nearest_bounds (x : ℤ) : |x - U * near x| ≤ U/2 := by
  change |x - 1099511627776 * ((x + 549755813888) / 1099511627776)| ≤ 549755813888
  rw [abs_le]
  omega

theorem point (v φ : Vec) (bf : ℤ) (h : basisOK φ bf = true) (j : Fin 26) :
    v j * φ j - U * (rounded v bf j * φ j) ≤ error φ bf j := by
  unfold basisOK at h
  obtain ⟨hc,ho,_⟩ := of_decide_eq_true h
  by_cases hj : j = 0
  · subst j
    rw [rounded,error,ite_eq_left rfl,ite_eq_left rfl]
    have t := mul_le_mul_of_nonneg_right (ceil_bounds (v 0)).1
      (show 0 ≤ φ 0 by rw [hc]; decide)
    linarith only [t]
  rw [rounded,error,ite_eq_right hj,ite_eq_right hj,← mul_assoc,← sub_mul]
  by_cases hl : j.val < 20
  · rw [ite_eq_left hl,ite_eq_left hl]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (nearest_bounds _) (abs_nonneg _)
  rw [ite_eq_right hl,ite_eq_right hl]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ceil_bounds _).1)
    (ho j (Nat.le_of_not_lt hl))

theorem upper (v φ : Vec) (bf : ℤ) (h : basisOK φ bf = true) :
    dot v φ ≤ U * dot (rounded v bf) φ := by
  have t := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ point v φ bf h j)
  unfold basisOK at h
  have b := t.trans (of_decide_eq_true h).2.2
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at b
  exact sub_nonpos.mp b

/-- Free transform on 20 ordinary fields. The lift and six auxiliary
columns extend to all 26 fields. -/
structure MapF where
  tf : Fin 20 → Vec
  vf : Vec
  wf : Fin 6 → Vec
  hf : Fin 20 → Fin 20 → ℤ
  sigma : Fin 20 → ℤ
  bf : ℤ

def core (v : Vec) (j : Fin 20) := v (j.castLE (by decide))
def aux (v : Vec) (j : Fin 6) := v (j.natAdd 20)

def transform (m : MapF) (v : Vec) (g : ℤ) : Vec := fun k ↦
  (∑ j, core v j * m.tf j k) + g * m.vf k + (∑ j, aux v j * m.wf j k)

def gaugeSq (m : MapF) (v : Vec) : ℤ :=
  (∑ i, (∑ j, m.hf i j * core v j)^2) + ∑ j, (m.sigma j * core v j)^2

def gaugeOK (m : MapF) (v : Vec) (g : ℤ) : Bool :=
  decide (0 ≤ g ∧ gaugeSq m v ≤ (g * U)^2)

theorem gauge_bound {m : MapF} {v : Vec} {g : ℤ} (h : gaugeOK m v g = true) :
    0 ≤ g ∧ gaugeSq m v ≤ (g * U)^2 := by
  exact of_decide_eq_true h

end FreeRound
