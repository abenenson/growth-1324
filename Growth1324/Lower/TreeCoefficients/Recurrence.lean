module

public import Growth1324.Lower.TreeCoefficients.Degree

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open TreeGaps RoundedParents Finset Rule
open scoped Classical
noncomputable section

def B (p : ℝ) (A D : Forest) (e : ℕ) :=
  ∑ r ∈ residual (cut A e) D, value p r

variable {p : ℝ} {A D : Forest}

theorem recover (A : Forest) (e : ℕ) : (cut A e).1 ++ (cut A e).2 = A :=
  List.take_append_drop e A

theorem restore (hp : 1/4 ≤ p) (hq : p < 1/2) (hn : 0 < size A + size D)
    (e : ℕ) (he : e ≤ A.length) :
    E p (cut A e) D = B p A D e + p^2 * smallRoot p * E p (cut A e) D +
      (if e = A.length then p^2 * smallRoot p * Z p A D else 0) := by
  let P := cut A e
  let s := (rules P D).erase (remOnly P D)
  have hP : P.1 ++ P.2 = A := recover A e
  have h0 : ¬(P = ([],[]) ∧ D = []) := by
    rintro ⟨h,rfl⟩
    rw [← hP, h] at hn
    exact Nat.lt_irrefl 0 hn
  have ne : childOnly A D ≠ remOnly P D := by
    intro h
    have a : A = [] := congrArg Rule.A h
    have d : D = [] := congrArg Rule.D h
    rw [a,d] at hn
    exact Nat.lt_irrefl 0 hn
  have mem : childOnly A D ∈ s ↔ e = A.length := by
    have m := child_mem P D
    rw [hP] at m
    unfold s
    rw [mem_erase, and_iff_right ne, m]
    change A.drop e = [] ↔ _
    rw [List.drop_eq_nil_iff]
    omega
  have br : B p A D e = ∑ r ∈ s.erase (childOnly A D), value p r := by
    unfold B Rule.residual
    rw [recover]
  have rest : (∑ r ∈ s, value p r) = B p A D e +
      (if e = A.length then p^2 * smallRoot p * Z p A D else 0) := by
    rw [br]
    by_cases h : e = A.length
    · rw [ite_eq_left h, ← sum_erase_add _ _ (mem.mpr h)]
      simp only [value, childOnly, (at_zero hp hq).2]
      ring
    · rw [ite_eq_right h, erase_eq_of_notMem (mt mem.mp h), add_zero]
  change E p P D = _
  refine (partition (by linarith : 0 < p) hq P D).trans ?_
  rw [ite_eq_right h0, zero_add,
    ← sum_erase_add _ _ (rem_mem P D)]
  have rem : value p (remOnly P D) = p^2 * smallRoot p * E p P D := by
    simp [value, remOnly, (at_zero hp hq).1, mul_assoc]
  change (∑ r ∈ s, value p r) + value p (remOnly P D) = _
  rw [rem, rest]
  unfold P
  ring

/-- Both equations for the unrestricted joint series at positive child degree. -/
theorem recurrence (hp : 1/4 ≤ p) (hq : p < 1/2) (hn : 0 < size A + size D) :
    Z p A D = (∑ e ∈ range (A.length+1), B p A D e) / (1 - 2 * p^2 * smallRoot p) ∧
    ∀ e ≤ A.length, E p (cut A e) D =
      (B p A D e + (if e = A.length then p^2 * smallRoot p * Z p A D else 0)) /
        (1 - p^2 * smallRoot p) :=
  eliminate (E := fun e => E p (cut A e) D) (B := B p A D)
    (forget (by linarith : 0 < p) hq A D) (restore hp hq hn)
    (smallRoot_denoms hp hq).1 (smallRoot_denoms hp hq).2

end
end Growth1324.Lower.TreeCoefficients
