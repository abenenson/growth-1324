module

public import Growth1324.Lower.TreeCoefficients.Partition

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients.Rule
open TreeGaps RoundedParents Finset
open scoped Classical
noncomputable section

def remOnly (P : Parts) (D : Forest) : Rule := ⟨false,false,[],[],P,D⟩
def childOnly (A D : Forest) : Rule := ⟨false,false,A,D,([],[]),[]⟩

def residual (P : Parts) (D : Forest) :=
  ((rules P D).erase (remOnly P D)).erase (childOnly (P.1 ++ P.2) D)

theorem rem_mem (P : Parts) (D : Forest) : remOnly P D ∈ rules P D := by
  simp [mem_rules, remOnly, out, dest, nextX, nextY, graft_nil, graft_empty,
    reflect_nil, reflect_twice]

theorem child_mem (P : Parts) (D : Forest) :
    childOnly (P.1 ++ P.2) D ∈ rules P D ↔ P.2 = [] := by
  obtain ⟨L,R⟩ := P
  simp [mem_rules, childOnly, out, dest, nextX, nextY, graft_nil, graft_empty,
    reflect_nil, reflect_twice, eq_comm]

variable {P : Parts} {D : Forest} {r : Rule}

theorem smaller (h : r ∈ residual P D) :
    size r.A + size r.D < deg P D ∧ deg r.P r.R < deg P D ∧
    size r.A ≤ size (P.1 ++ P.2) ∧ size r.D ≤ size D ∧
    size (r.P.1 ++ r.P.2) ≤ size (P.1 ++ P.2) ∧ size r.R ≤ size D := by
  rw [residual, mem_erase, mem_erase, mem_rules] at h
  obtain ⟨hl,hr,rfl,rfl⟩ := h
  obtain ⟨x,y,A,B,⟨L,R⟩,G⟩ := r
  have hs := sizes ⟨x,y,A,B,(L,R),G⟩
  simp only [deg, hs.1, hs.2, size_append L]
  by_cases hx : x = false
  · subst x
    by_cases hy : y = false
    · subst y
      have h₁ : size A + size B ≠ 0 := by
        intro hz
        obtain rfl := empty_of_size (show size A = 0 by omega)
        obtain rfl := empty_of_size (show size B = 0 by omega)
        apply hr
        simp [remOnly, out, dest, nextX, nextY, graft_nil, graft_empty,
          reflect_nil, reflect_twice]
      have h₂ : size L + size R + size G ≠ 0 := by
        intro hz
        obtain rfl := empty_of_size (show size L = 0 by omega)
        obtain rfl := empty_of_size (show size R = 0 by omega)
        obtain rfl := empty_of_size (show size G = 0 by omega)
        apply hl
        simp [childOnly, out, dest, nextX, nextY, graft_nil, graft_empty,
          reflect_nil, reflect_twice]
      simp only [Bool.toNat_false]; omega
    · have h : y = true := by cases y <;> first | rfl | contradiction
      rw [h, Bool.toNat_true]; omega
  · have h : x = true := by cases x <;> first | rfl | contradiction
    rw [h, Bool.toNat_true]; omega

theorem zero_rules : rules ([],[]) [] = {remOnly ([],[]) []} := by
  ext r
  rw [mem_singleton]
  constructor
  · intro h
    by_contra ne
    have u : r ∈ residual ([],[]) [] :=
      mem_erase.mpr ⟨ne, mem_erase.mpr ⟨ne,h⟩⟩
    exact Nat.not_lt_zero _ (smaller u).1
  · rintro rfl
    exact rem_mem _ _

theorem at_zero {p : ℝ} (hp : 1/4 ≤ p) (hq : p < 1/2) :
    Z p [] [] = smallRoot p ∧ E p ([],[]) [] = smallRoot p := by
  have h : 0 < p := by linarith
  have eq := partition h hq ([],[]) []
  rw [zero_rules, sum_singleton] at eq
  refine degree_zero (E := fun e => E p (cut [] e) []) hp hq (forget h hq [] []) ?_
    (zero_bound h hq)
  simpa [cut, value, remOnly, mul_assoc] using eq

end
end Growth1324.Lower.TreeCoefficients.Rule
