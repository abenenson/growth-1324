module

public import Growth1324.Lower.BlockRenewal.Assembly

@[expose] public section

/-! Renewal uses the fiber of concatenation. In the stack recursion one
first fixes the physical destination and shuffle, then sums over the
entire fiber of destination splits. -/
namespace Growth1324.Lower.BlockRenewal
open TreeGaps DecoratedStacks
open scoped ENNReal
noncomputable section
variable {D : Library} {Q : Test D} {r p : ℝ} {H : ℕ}

def nn {A : Type} (w : A → ℝ) := fun a => ENNReal.ofReal (w a)

/-- Sum of products over all consecutive block splits of a physical row. -/
def R (u : Block D → ℝ) := mass glue (pay (nn u))

def Majorizes (H : ℕ) (r : ℝ) (u : Block D → ℝ) : Prop :=
  ∀ F : Forest, R u F ≤ ENNReal.ofReal (Z H F r)

theorem R_empty (u : Block D → ℝ) : R u [] = 1 :=
  mass_nil (fun _ => ⟨glue_nil, by rintro rfl; rfl⟩) _

theorem R_zero (D : Library) (F : Forest) :
    R (0 : Block D → ℝ) F = if F = [] then 1 else 0 := by
  classical
  rw [R, mass_point, tsum_eq_single []]
  · simp [pay, glue, eq_comm]
  · intro l ne
    cases l with
    | nil => contradiction
    | cons a l => simp [pay_cons, nn]

theorem initial_majorant (D : Library) (r : ℝ) : Majorizes 0 r (0 : Block D → ℝ) := by
  intro F
  rw [R_zero, Z_zero]
  split <;> simp

theorem R_total (u : Block D → ℝ) :
    (∑' F, R u F) = ∑' n : ℕ, (∑' a, nn u a) ^ n := by
  rw [R, mass_total, ← mass_total List.length]
  simp only [mass_length]

/-- The strict inequality uses every length, including the empty product. -/
theorem terminal {u : Block D → ℝ} (hu : ∀ a, 0 ≤ u a)
    (h : Majorizes H r u) (hz : Summable (fun F => Z H F r)) :
    (∑' a, u a) < 1 := by
  have le := (tsum_le_tsum h).trans_lt hz.tsum_ofReal_lt_top
  rw [R_total, tsum_geometric_lt_top] at le
  rw [← ENNReal.ofReal_lt_one, ENNReal.ofReal_tsum_of_nonneg hu Summable.of_finite]
  exact le

abbrev Address (D : Library) (F : Forest) :=
  Σ j : Next F, Fiber (glue (D := D)) j.1

def charge (r : ℝ) (u : Block D → ℝ) (F : Forest) (a : Address D F) :=
  ENNReal.ofReal (B r F) *
    (ENNReal.ofReal (V r F a.1.1 a.1.2.val) * pay (nn u) a.2.val)

theorem charge_bound {u : Block D → ℝ} (h : Majorizes H r u)
    (a : Subcritical r p) (F : Forest) :
    (∑' t, charge r u F t) ≤ ENNReal.ofReal (Z (H+1) F r) := by
  have hr := a.lt.trans a.small
  have z := Z_head_sum a H F
  have v (j : Next F) := (V_pos hr (join_iff.mpr j.2.property.1)).le
  have b := (B_pos a.pos hr F).le
  rw [tsum_sigma', ← z.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg b (mul_nonneg (v j) (Z_nonneg a.pos hr H j.1))) z.summable]
  apply tsum_le_tsum
  intro j
  simp only [charge, ENNReal.tsum_mul_left, ENNReal.ofReal_mul b, ENNReal.ofReal_mul (v j)]
  exact mul_le_mul le_rfl (mul_le_mul le_rfl (h j.1) zero_le zero_le) zero_le zero_le

abbrev fromParts (Q : Test D) := glue ∘ List.map (source (Q := Q))

theorem assemble_row {F : Forest} (l : Fiber (fromParts Q) F) : (assemble l.val).x = F :=
  (assemble_x _).trans l.property

def locate (h : Excludes Q) (F : Forest) (l : Fiber (fromParts Q) F) : Address D F :=
  ⟨⟨glue (assemble l.val).y, (assemble l.val).s, by
    simpa only [Board.legal, assemble_row l] using assemble_legal h l.val⟩, (assemble l.val).y, rfl⟩

theorem locate_inj (h : Excludes Q) (F : Forest) : Function.Injective (locate h F) := by
  intro l k e
  apply Subtype.ext
  apply assemble_inj
  exact Board.ext ((assemble_row l).trans (assemble_row k).symm)
    (congrArg (fun a : Address D F => a.2.val) e)
    (congrArg (fun a : Address D F => a.1.2.val) e)

theorem charge_locate (h : Excludes Q) (F : Forest) (l : Fiber (fromParts Q) F)
    (u : Block D → ℝ) :
    charge r u F (locate h F l) = (assemble l.val).bill r (nn u) := by
  simp only [charge, locate, Board.bill, assemble_row l]

/-- The comparison for one true block extends to all splits simultaneously. -/
theorem renewal {u u' : Block D → ℝ} (a : Subcritical r p) (h : Excludes Q)
    (old : Majorizes H r u)
    (one : nn u' ≤ mass (source (Q := Q)) (price r (nn u))) :
    Majorizes (H+1) r u' := by
  intro F
  have step := mass_mono glue (pay_mono one) F
  rw [← mass_map, mass_comp] at step
  apply step.trans
  apply le_trans _ (charge_bound old a F)
  apply le_trans _ (tsum_comp_le_tsum_of_injective (locate_inj h F) (charge r u F))
  apply tsum_le_tsum
  intro l
  exact le_of_eq ((bill_assemble a.pos (a.lt.trans a.small) h (nn u) l.val).symm.trans
    (charge_locate h F l u).symm)

end
end Growth1324.Lower.BlockRenewal
