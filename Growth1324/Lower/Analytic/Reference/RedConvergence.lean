module

public import Growth1324.Lower.Analytic.Reference.RedRuns

/-! # Convergence of the eight-weight red runs

For `0 ≤ t ≤ 1/5` at marker one, adding one fifth of each stripped coordinate gives
a nonnegative function whose decrease pays at least one quarter of
the marker value at every insertion level.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Finset
noncomputable section

def potential : Obs :=
  chosen.marker 1 + (1/5:ℝ) •
    (chosen.strip 1 leaf + chosen.strip 1 twig + chosen.strip 1 two)

def Positive (F : Input) := ∀ M : Obs, (∀ p, 0 ≤ M p) → 0 ≤ F M

def start (p : Forest) : Input where
  toFun M := M p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem start_pos (p : Forest) : Positive (start p) := fun _ h ↦ h p

theorem x_pos : 0 < chosen.x := by norm_num [chosen]

theorem slope (p : Forest) : 0 < chosen.basic p / chosen.x := by
  apply chosen.slopes x_pos
  rw [prices]
  intro k
  fin_cases k <;> norm_num

theorem marker_bounds {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (p : Forest) :
    0 ≤ chosen.marker s p ∧ chosen.marker s p ≤ chosen.marker 1 p := by
  induction p with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | node u f _ ih =>
    have b : 0 ≤ chosen.factor s u := add_nonneg zero_le_one (mul_nonneg (slope u).le hs)
    have c : chosen.factor s u ≤ chosen.factor 1 u :=
      add_le_add_right (mul_le_mul_of_nonneg_left hs' (slope u).le) _
    rw [marker,marker]
    exact ⟨mul_nonneg b ih.1,mul_le_mul c ih.2 ih.1 (b.trans c)⟩

theorem strip_nn (r p : Forest) : 0 ≤ chosen.strip 1 r p := by
  induction p with
  | nil => exact le_rfl
  | node u f _ ih =>
    rw [strip]
    have b : 0 ≤ chosen.factor 1 u := add_nonneg zero_le_one (mul_nonneg (slope u).le zero_le_one)
    exact add_nonneg (by unfold iso; split <;> norm_num) (mul_nonneg b ih)

theorem potential_nn (p : Forest) : 0 ≤ potential p := by
  simp only [potential,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact add_nonneg (marker_bounds zero_le_one le_rfl p).1 (mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg (strip_nn _ _) (strip_nn _ _)) (strip_nn _ _)))

variable {t : ℝ} {F : Input}

theorem levels (ht : 0 ≤ t) (h : Positive F) (n : ℕ) : Positive (chosen.level t F n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro M hM
    apply ih (chosen.step t M)
    intro p
    change 0 ≤ t * chosen.insert p M
    rw [Weights.insert,cuts_sum]
    apply mul_nonneg ht
    apply List.sum_nonneg
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (positive _).le (hM _)

theorem decay (ht : 0 ≤ t) (ht' : t ≤ 1/5) (p : Forest) :
    chosen.step t potential p + (1/4)*chosen.marker 1 p ≤ potential p := by
  have h₁ := (marker_bounds zero_le_one le_rfl p).1
  have h₂ := strip_nn leaf p
  have h₃ := strip_nn twig p
  have h₄ := strip_nn two p
  have eq : chosen.step t (chosen.marker 1) p = _ := chosen.insert_value 1 t x_pos.ne' one_ne_zero p
  have l : chosen.step t (chosen.strip 1 leaf) p = t*chosen.marker 1 p :=
    congrArg (t * ·) (chosen.insert_l 1 p)
  have r : chosen.step t (chosen.strip 1 twig) p = t*(chosen.y*chosen.strip 1 leaf p) :=
    congrArg (t * ·) (chosen.insert_tree 1 p)
  have dq : chosen.step t (chosen.strip 1 two) p = t*chosen.strip 1 leaf p :=
    congrArg (t * ·) (chosen.insert_ll 1 p)
  simp only [potential,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,eq,l,r,dq]
  norm_num [cs,ell,leafExtra,m,dt,dll,treeExtra,twoExtra,y,c,d,chosen] at *
  linarith only [ht,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right ht' h₁,
    mul_le_mul_of_nonneg_right ht' h₂,mul_le_mul_of_nonneg_right ht' h₃,
    mul_le_mul_of_nonneg_right ht' h₄]
/-- For `0 ≤ t ≤ 1/5`, the red run converges for positive inputs and markers in [0,1]. -/
theorem converges (ht : 0 ≤ t) (ht' : t ≤ 1/5) (h : Positive F)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    chosen.Converges t F (chosen.marker s) := by
  apply summable_of_sum_range_le (c := 4 * F potential)
  · exact fun n ↦ levels ht h n _ (fun p ↦ (marker_bounds hs hs' p).1)
  intro n
  have bound : (∑ j ∈ range n, chosen.level t F j (chosen.marker s)) +
      4 * chosen.level t F n potential ≤ 4 * F potential := by
    induction n with
    | zero => simp [level]
    | succ n ih =>
      have hb := levels ht h n (potential - chosen.step t potential -
          (1/4:ℝ) • chosen.marker s) (fun p ↦ by
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        linarith only [decay ht ht' p,(marker_bounds hs hs' p).2])
      simp only [map_sub,map_smul,smul_eq_mul] at hb
      rw [sum_range_succ,level,LinearMap.comp_apply]
      linarith only [ih,hb]
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (levels ht h n _ potential_nn))).trans bound

theorem run_value (ht : 0 ≤ t) (ht' : t ≤ 1/5) (h : Positive F)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    (chosen.H s t - chosen.cs s t) * (chosen.run s t F).val =
      chosen.J s t (chosen.initial s F) - chosen.cs s t * (chosen.run 0 t F).val :=
  chosen.red_run s t F x_pos.ne' hs.ne' (converges ht ht' h hs.le hs')
    (converges ht ht' h le_rfl zero_le_one)

end
end Domino.Motif.Eight
