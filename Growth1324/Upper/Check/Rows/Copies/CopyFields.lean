import Growth1324.Upper.Check.Rows.Copies.CopyScales

open Coefficient Assembly Packed BlockZ
namespace CopyZ

variable {n : ℕ} (b : PayCheck.Book n) (P : Policy) (M : Transfer n)
    (D : Layout M.m) (v : FreeRound.Vec) (G : ℤ) (w : FreeRound.Vec)

def droppedAt (j : Field) := decide (P.width ≤ j.val ∧ j.val < 20)
def kept (j : Field) : ℤ := if droppedAt P j then 0 else v j

def delta (j : Field) :=
  (w j - kept P v j) * base (fr D) - G * D.V j * base (40+fr D-(D.g+D.e))

def fieldZ (j : Field) :=
  if j = 0 ∨ 20 ≤ j.val then
    let d := delta P M D v G w j
    decide ((droppedAt P j → w j = 0) ∧ 0 ≤ d ∧ d < base (fr D))
  else decide (kept P v j = w j)

theorem keptSpec (j : Field) :
    unpack v j - lost P.width (unpack v) j = ExactGap.price (kept P v j) := by
  by_cases h : P.width ≤ j.val ∧ j.val < 20 <;>
    simp [lost,unpack,kept,droppedAt,h,ExactGap.price]

theorem ceilSpec (hv : M.V = dyad D.e D.V) (j : Field) :
    ceilingOK (major P M (unpack v) (value D.g G) j) (unpack w j) = true ↔
      inside (fr D) (delta P M D v G w j) := by
  have h : D.g + D.e ≤ 40 + fr D := by unfold fr; omega
  rw [major,keptSpec,hv]
  change ceilingOK (_ + value D.g G * value D.e (D.V j)) (ExactGap.price (w j)) = true ↔ _
  rw [product,raiseScale _ _ h,scaledPrice (fr D),scaledAdd,BlockZ.ceiling]
  unfold inside delta
  rw [sub_mul]
  omega

theorem fieldSpec (hf : factor b P M = true) (hv : M.V = dyad D.e D.V) (j : Field) :
    fieldZ P M D v G w j = true ↔
    (P.width ≤ j.val → j.val < 20 → w j = 0) ∧
    (if j = 0 ∨ 20 ≤ j.val then
      ceilingOK (major P M (unpack v) (value D.g G) j) (unpack w j)
    else decide (major P M (unpack v) (value D.g G) j = unpack w j)) = true := by
  by_cases h : j = 0 ∨ 20 ≤ j.val
  · simp only [fieldZ,ite_eq_left h,decide_eq_true_eq,ceilSpec P M D v G w hv,
      droppedAt,inside,and_imp]
  have hh := (Bool.and_eq_true_iff.mp hf).1
  rw [decide_eq_true_eq] at hh
  have z := hh j
    (fun e => h (.inl e)) (by omega)
  rw [fieldZ,ite_eq_right h,ite_eq_right h,decide_eq_true_eq,decide_eq_true_eq,
    major,keptSpec,z,mul_zero,add_zero,unpack,priceEq]
  exact ⟨fun eq => ⟨fun a c => eq.symm.trans (by simp [kept,droppedAt,a,c]),eq⟩,And.right⟩

end CopyZ
