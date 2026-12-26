import Growth1324.Upper.Check.Basis.ReserveTest
import Tests.Upper.Payments.WalkRefusals

namespace ExtraHostile
open ExactGap ExtraWalk ExtraZ Signed Contour Sharded

theorem rounding_unsound :
    Packed.rd 30 .nearest A = 0 ∧ 0 < A ∧ entry 0 1 0 0 = false := by
  decide +kernel

theorem threshold :
    A * Q^10 * (1 * 2^40) = Q * Q^10 * (A*2^10) ∧
    entry 40 1 (A*2^10) 0 = true ∧ entry 39 1 (A*2^10) 0 = true ∧
    entry 41 1 (A*2^10) 0 = false ∧
    entry 39 1 (A*2^10-1) 0 = true ∧ entry 40 1 (A*2^10-1) 0 = false ∧
    entry 40 (-1) (-(A*2^10)) 0 = true ∧ entry 39 (-1) (-(A*2^10)) 0 = false := by
  decide +kernel

theorem strict_unit : entry 40 1 (A*2^10) 1 = false ∧
    ¬ A * Q^10 * (1 * 2^40) + 1 ≤ Q * Q^10 * (A*2^10) := by
  decide +kernel

variable {n l : ℕ} (e : Site ≃ Fin n) (q : Weights) (T : BasisZ.Tables n l)

theorem off_scale (h : T.σF + 40 = T.σR) :
    check e q T 39 = false ∧ check e q T 41 = false := by
  have lo : T.σF + 39 ≠ T.σR := by omega
  have hi : T.σF + 41 ≠ T.σR := by omega
  simp [check,lo,hi]

theorem empty (a : BasisZ.Tables n 0) (δ : ℕ) :
    check e q a δ = true ↔ a.σF + δ = a.σR := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨And.left,fun h => ⟨h,PayCheck.all_sites.mpr fun _ =>
    decide_eq_true fun _ j => Fin.elim0 j⟩⟩

theorem ranks (f : Reserve n → ℤ) (s : State) :
    accumR e q f 0 (0,s) = 0 ∧
    accumR e q f 0 (1,s) = f (0,e (finish s)) ∧
    accumR e q f 0 (7,s) = f (7,e (finish s)) := ⟨rfl,rfl,rfl⟩

theorem zero_walk (k : ℕ) (z : Floor.R × State) :
    accumR e q (fun _ => 0) k z = 0 := by
  have hz (u : Floor.R × State) : ExtraWalk.close e (fun _ => 0) u = 0 := by
    unfold ExtraWalk.close
    split <;> rfl
  induction k generalizing z with
  | zero => exact hz z
  | succ k ih => rw [accumR,ih,hz,mul_zero,zero_mul,mul_zero,add_zero]

/-- At the last site X is 1 for every reserve. The other columns are zero. -/
def fault : BasisZ.Tables 16796 1 :=
  ⟨0,0,1,0,fun _ _ _ => 0,fun _ _ _ => 0,
    fun _ _ i => if i.val = 16795 then 1 else 0,fun _ _ _ => 0⟩

variable (u : Site ≃ Fin 16796)

theorem fault_iff (i : Fin 16796) : siteOK u q fault 0 i = true ↔ i.val ≠ 16795 := by
  unfold siteOK
  rw [decide_eq_true_eq]
  simp only [fault,zero_walk]
  constructor
  · intro h bad
    have t := h 0 0
    rw [ite_eq_left bad] at t
    exact Bool.false_ne_true (rounding_unsound.2.2.symm.trans t)
  intro h r j
  rw [ite_eq_right h]
  decide +kernel

theorem last_window :
    (∀ j, j < 4 → window (siteOK u q fault 0) j = true) ∧
    width 16796 4 = 412 ∧ Graph.Binding.Mask.start 4 = 16384 ∧
    window (siteOK u q fault 0) 4 ≠ true ∧ window (siteOK u q fault 0) 5 ≠ true ∧
    check u q fault 0 ≠ true := by
  have bad : siteOK u q fault 0 16795 ≠ true := fun h =>
    (fault_iff q u _).mp h rfl
  refine ⟨?_,by decide,by decide,?_,?_,?_⟩
  · intro j hj
    rw [window_iff]
    refine ⟨by unfold Graph.Binding.Mask.start; omega,fun i hi => (fault_iff q u i).mpr ?_⟩
    omega
  · exact fun h => bad (((window_iff _).mp h).2 16795 (by decide))
  · intro h
    exact (by decide : ¬ Graph.Binding.Mask.start 5 < 16796) ((window_iff _).mp h).1
  exact fun h => bad (PayCheck.all_sites.mp (Bool.and_eq_true_iff.mp h).2 _)

theorem origin (w : PayWalk.Walk n) (ok : PayWalk.walkOK e q (e WalkHostile.nested) w = true) :
    let x := fun i => if i = e WalkHostile.nested then (1:ℤ) else 0
    entry 0 (x (e WalkHostile.nested)) 0 0 = false ∧ entry 0 (x w.cells[0].1) 0 0 = true := by
  dsimp only
  rw [ite_eq_left rfl,ite_eq_right (WalkHostile.origin_mismatch e q w ok).2]
  decide +kernel

end ExtraHostile
