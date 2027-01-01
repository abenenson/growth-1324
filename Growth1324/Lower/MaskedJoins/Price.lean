module

public import Growth1324.Lower.MaskedJoins.Gaps
public import Growth1324.Lower.VectorSupport

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open Growth1324.Forest.Trace TreeGaps BlockRenewal VectorSupport
noncomputable section
open scoped Classical

def offset (h : ℝ) (A : Forest) := if A = [] then (1 : ℝ) else h

/-- The normalization includes the first available gap and divides by
w while an active tree remains. Tree and block boundaries are distinct. -/
def charge (h : ℝ) (A H G : Forest) (s : Bits) :=
  offset h A * h ^ G.length * (h⁻¹) ^ cuts (gapsAt A H G) s

variable {A H G I J K D : Forest} {u v s : Bits} {h : ℝ}

theorem charge_nonneg (hh : 0 ≤ h) : 0 ≤ charge h A H G s := by
  unfold charge offset
  split <;> positivity

theorem reward (hh : h ≠ 0) (A H G : Forest) :
    h * (h⁻¹) ^ tick (both (gapsAt A H G) []) = offset h A := by
  have e : both (gapsAt A H G) [] ↔ A = [] :=
    ⟨fun g => ready_zero.mp g.1, fun g => ⟨ready_zero.mpr g, boundary_zero _⟩⟩
  rw [e]
  by_cases g : A = [] <;> simp [offset,tick,g,hh]

theorem price_x (hh : h ≠ 0)
    (x : Shift (gapsAt A H G) (gapsAt J K G) [true]) :
    charge h A H G (true :: s) = offset h A * h⁻¹ * charge h J K G s := by
  change charge h A H G ([true] ++ s) = _
  unfold charge
  rw [cuts_shift (by simp) (by intro i a b; simp at b; omega) x, pow_add,
    ← reward hh J K G]
  field_simp

theorem price_y (hh : h ≠ 0) (j : Join I [node D] u) (st : u[0]? = some false)
    (last : ∃ w, u = w ++ [false])
    (x : ∀ n, ready A H (size I + n) ↔ ready J K n) :
    charge h A H (node D :: G) (u ++ v) = offset h A * charge h J K G v := by
  have ne : u ≠ [] := by intro e; simp [e] at st
  have num : u.count false = half (node D) := by
    rw [j.2, size_cons, show size [] = 0 from rfl, add_zero]
  have c : Clear (gapsAt A H (node D :: G)) u :=
    y_clear st last num (fun _ a => a)
  have d : Shift (gapsAt A H (node D :: G)) (gapsAt J K G) u :=
    y_shift j x (boundary_after _ _)
  unfold charge
  rw [cuts_shift ne c d, pow_add, ← reward hh J K G, List.length_cons, pow_succ]
  ring

theorem price_initial (hh : h ≠ 0) (j : Join H G s) :
    h^H.length * charge h [] H G s =
      h^(H.length + G.length - cuts (physical H G) s) := by
  have eq : gapsAt [] H G = physical H G := by rw [gapsAt, ready_nil, physical]
  have le : cuts (physical H G) s ≤ H.length + G.length := by
    rw [physical_cuts]
    have := k_add_gaps j
    omega
  rw [charge, eq, offset, ite_eq_left rfl, one_mul, ← mul_assoc, ← pow_add,
    inv_pow, ← div_eq_mul_inv, eq_comm, eq_div_iff (pow_ne_zero _ hh), ← pow_add,
    Nat.sub_add_cancel le]

namespace ReadingMap
variable {B : Library} (L : ReadingMap B)

theorem projected_price (p : ℝ) (hp : p < 1) (I : Index B) (J : List (Index B))
    (j : Join (L.forest I.val) (L.forest (shapes J)) s) :
    projectedV B p I.val (shapes J) s =
      (1-p)^I.val.length * charge (1-p) [] (L.forest I.val) (L.forest (shapes J)) s := by
  have e := price_initial (sub_pos.mpr hp).ne' j
  rw [L.physical_eq] at e
  simpa only [projectedV,forest,List.length_map] using e.symm

theorem seed (j : Fin B.m) :
    L.test (flat j) [doubleton B] (word B (j.val+1) [B.pair]) := L.flat_test _ _ _

theorem feedback (J : Index B) (j : Fin B.m) (_ : extra B J.val = j.val+1) :
    L.test (flat j) [J] (word B 1 J.val) := L.flat_test _ _ _

theorem lone (j : Fin B.m) (_ : j.val = 0) :
    L.test (flat j) [] [true] := L.flat_test _ _ _
end ReadingMap

end
end Growth1324.Lower.MaskedJoins
