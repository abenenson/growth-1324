import Growth1324.Upper.Check.Rows.Copies.CopyReceipt

open Coefficient Packed BlockZ
namespace CopyZ

variable {n : ℕ} (P : Policy) (M : Transfer n) (D : Layout M.m)
    (v : FreeRound.Vec) (G : ℤ) (w : FreeRound.Vec)

theorem lowG (h : D.g ≤ 40+D.h) :
    nr D = D.h ∧ q D G = (G * base (40+D.h-D.g))^2 := by
  have e : nr D = D.h := by unfold nr; omega
  exact ⟨e,by rw [q,e]⟩

theorem highG (h : 40+D.h < D.g) (i : Fin M.m) (j : Fin D.k) :
    entry D i j = D.H i (D.pick j) * base (D.g-(40+D.h)) ∧ q D G = G^2 := by
  have e : nr D - D.h = D.g-(40+D.h) := by unfold nr; omega
  have f : 40+nr D-D.g = 0 := by unfold nr; omega
  simp [entry,q,e,f,base]
/-- One step past the boundary for `D.g`, `q D y` is `y^2`. For nonzero `y` this is less than the scaled square on the right. -/
theorem highGReject (h : D.g = 40+D.h+1) (y : ℤ) (hy : y ≠ 0) :
    q D y = y^2 ∧ y^2 < (y * base (nr D-D.h))^2 := by
  have e : nr D - D.h = 1 := by unfold nr; omega
  have f : 40+nr D-D.g = 0 := by unfold nr; omega
  rw [q,f,e,show base 0 = 1 by rfl,show base 1 = 2 by rfl,mul_one,mul_pow]
  exact ⟨rfl,lt_mul_of_one_lt_right (sq_pos_of_ne_zero hy) (by norm_num)⟩

theorem lowProduct (h : D.g + D.e ≤ 40) (j : Field) :
    inside (fr D) (delta P M D v G w j) ↔
      w j - kept P v j = G * D.V j * base (40-(D.g+D.e)) := by
  have e : fr D = 0 := by unfold fr; omega
  rw [inside,delta,e,show base 0 = 1 by rfl,mul_one,Nat.add_zero]
  omega

theorem highProduct (h : 40 < D.g + D.e) (j : Field) :
    delta P M D v G w j =
    (w j - kept P v j) * base (D.g+D.e-40) - G * D.V j := by
  have e : 40+fr D-(D.g+D.e) = 0 := by unfold fr; omega
  rw [delta,e,show base 0 = 1 by rfl,mul_one,fr]

theorem special (j : Field) (h : j = 0 ∨ 20 ≤ j.val) :
    fieldZ P M D v G w j = true ↔
      (droppedAt P j → w j = 0) ∧ inside (fr D) (delta P M D v G w j) := by
  simp only [fieldZ,ite_eq_left h,decide_eq_true_eq,inside]

theorem zeroWidth (h : P.width = 0) :
    fieldZ P M D v G w 0 = true ↔
    w 0 = 0 ∧ inside (fr D) (-(G * D.V 0 * base (40+fr D-(D.g+D.e)))) := by
  rw [special P M D v G w 0 (.inl rfl)]
  have z : droppedAt P 0 = true := by simp [droppedAt,h]
  by_cases a : w 0 = 0 <;> simp [a,z,delta,kept]

theorem zeroKept (h : 0 < P.width) :
    fieldZ P M D v G w 0 = true ↔
    inside (fr D) ((w 0-v 0)*base (fr D) - G*D.V 0*base (40+fr D-(D.g+D.e))) := by
  rw [special P M D v G w 0 (.inl rfl)]
  simp [delta,kept,droppedAt,not_le.mpr h]

theorem middleField (j : Field) (ne : j ≠ 0) (u : j.val < 20) :
    fieldZ P M D v G w j = true ↔
      (if P.width ≤ j.val then 0 else v j) = w j := by
  simp [fieldZ,kept,droppedAt,ne,u,not_le.mpr u]

theorem negativeKept (j : Field) (ne : j ≠ 0) (u : j.val < 20)
    (lo : j.val < P.width) (neg : v j < 0) (ok : fieldZ P M D v G w j = true) : w j < 0 := by
  rw [middleField P M D v G w j ne u,ite_eq_right (not_le.mpr lo)] at ok
  exact ok ▸ neg

theorem padFailure (j : Field) (lo : P.width ≤ j.val) (hi : j.val < 20)
    (bad : w j ≠ 0) : formedZ P M D v G w ≠ true := by
  intro ok
  have f := PayCheck.all_sites.mp (Bool.and_eq_true_iff.mp ok).2 j
  by_cases z : j = 0
  · exact bad (((special P M D v G w j (.inl z)).mp f).1 (by simp [droppedAt,lo,hi]))
  rw [middleField P M D v G w j z hi,ite_eq_left lo] at f
  exact bad f.symm

theorem ceilingBoundary (j : Field) (h : j = 0 ∨ 20 ≤ j.val)
    (bad : delta P M D v G w j < 0 ∨ base (fr D) ≤ delta P M D v G w j) :
    fieldZ P M D v G w j ≠ true := by
  rw [Ne,special P M D v G w j h,inside]
  omega

theorem halfBelow (j : Field) (hj : 20 ≤ j.val) (scale : D.g + D.e = 41)
    (negative : G*D.V j = -1) :
    fieldZ P M D v G w j = true ↔ w j = v j := by
  rw [special P M D v G w j (.inr hj),highProduct P M D v G w (by omega),negative]
  have live : droppedAt P j = false := by simp [droppedAt,not_lt.mpr hj]
  simp only [inside,fr,scale,kept,live,Bool.false_eq_true,ite_false,false_implies,true_and,
    show base (41-40) = 2 by rfl]
  omega

theorem halfAbove (j : Field) (hj : 20 ≤ j.val) (scale : D.g + D.e = 41)
    (positive : G*D.V j = 1) :
    fieldZ P M D v G w j = true ↔ w j = v j + 1 := by
  rw [special P M D v G w j (.inr hj),highProduct P M D v G w (by omega),positive]
  have live : droppedAt P j = false := by simp [droppedAt,not_lt.mpr hj]
  simp only [inside,fr,scale,kept,live,Bool.false_eq_true,ite_false,false_implies,true_and,
    show base (41-40) = 2 by rfl]
  omega

end CopyZ
