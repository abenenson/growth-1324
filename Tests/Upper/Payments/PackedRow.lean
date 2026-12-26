import Growth1324.Upper.Check.Payments.Rows.TransitionMass

namespace PayPackedTests
open PayPack PayCheck ExactGap FreeRound

/-- Three-bit fields with base eight and two-field ones word nine. -/
theorem tiesAndEnds :
    test 2 0 (0,0) = true ∧ test 2 1 (0,0) = true ∧
    test 2 9 (0,0) = true ∧ test 2 9 (27,3) = true ∧
    test 2 9 (-1,1) = false ∧ test 2 9 (-8,1) = false ∧
    test 2 9 (23,3) = false ∧ test 2 9 (-5,3) = false := by
  decide

theorem signedBoundary :
    test 2 1 (3,3) = true ∧ test 2 1 (-3,3) = false ∧
    safe 2 (4,4) = false ∧ safe 2 (-4,4) = false ∧
    safe 2 (32,4) = false ∧ safe 2 (-32,4) = false := by
  decide

/-- The two opposite aliases [8,-1] and [-8,1] have the same packed integer as zero. -/
theorem aliases :
    sign (8 + 8*(-1)) 36 = true ∧ sign (-8 + 8*1) 36 = true ∧
    test 2 9 (8 + 8*(-1),8) = false ∧ test 2 9 (-8 + 8*1,8) = false := by
  decide

theorem cancellation :
    (0 : ℤ) ≤ 2-2 ∧ sign (2-2) 4 = true ∧
    test 2 1 (minus (constant 1 2) (constant 1 2)) = false := by
  decide

def sample (i : ℕ) : ℤ := if i = 0 then -2 else 1
def swapped (i : ℕ) : ℤ := if i = 0 then 1 else -2

theorem orderAndPadding :
    source 3 2 3 sample (33,2) = true ∧ source 3 2 3 swapped (12,2) = true ∧
    source 3 2 3 swapped (33,2) = false ∧ source 3 2 3 sample (12,2) = false ∧
    source 3 2 3 sample (97,2) = false ∧ source 3 2 3 sample (1,2) = false ∧
    source 3 2 3 sample (33,1) = false ∧ source 3 2 3 sample (33,3) = false ∧
    source 3 0 3 sample (1,0) = false ∧ source 3 0 3 sample (0,0) = true := by
  decide

theorem wrongScales :
    source 4 2 3 sample (33,2) = false ∧ source 3 2 2 sample (33,2) = false ∧
    source 3 2 2 sample (24,2) = true ∧ source 3 1 1 sample (-1,2) = false ∧
    source 3 1 4 (fun _ => 4) (8,4) = false ∧
    onesOK 3 2 9 = true ∧ onesOK 3 2 1 = false ∧ onesOK 3 2 73 = false ∧
    onesOK 4 2 9 = false ∧ sign (-8) 4 = false := by
  decide

theorem missingMask :
    sign (-8) 0 = true ∧ sign (-8) 36 = false ∧ sign (8-1) 32 = true ∧
    sign (8-1) 36 = false ∧ onesOK 3 2 0 = false ∧ onesOK 3 2 8 = false := by
  decide

theorem oddSplit :
    tree 3 3 3 3 sample = (289,2) ∧ source 3 3 3 sample (33,2) = false ∧
    source 3 3 3 sample (289+512,2) = false := by
  decide

theorem signedMix :
    mix 9 3 (fun _ => (33,2)) (fun j => if j = 0 then -2 else 0) = (-12,4) := by
  have term (j : Fin 26) : |if j = 0 then (-2 : ℤ) else 0| * 2 =
      if j = 0 then 4 else 0 := by split <;> decide
  simp [mix,ite_mul,term]

theorem rounding :
    rounded (fun _ => -U-1) 3 0 = 2 ∧
    rounded (fun _ => -U/2) 0 1 = 0 ∧
    rounded (fun _ => -U/2-1) 0 19 = -1 ∧
    rounded (fun _ => -U/2-1) 0 20 = 0 ∧
    rounded (fun _ => 1) 0 25 = 1 := by
  decide

theorem paymentScales :
    stepOK Q 0 (A*U) = true ∧ stepOK Q 1 (A*U) = false ∧
    stepOK Q 0 A = false ∧ stepOK Q 0 (A*U-1) = false ∧
    capOK U 1 = true ∧ capOK (U+1) 1 = false ∧
    labelOK 1 1 U = true ∧ labelOK 1 1 (U-1) = false ∧
    labelOK (-1) 1 (-U) = true ∧ labelOK (-1) 1 (-U-1) = false := by
  decide +kernel

theorem empty {n : ℕ} (C : Columns) (d : Graph.Binding.Tables) (b : Book n) :
    runCode C d b [] = (decide (0 < b.h []) && decide (b.h [] = U)) ∧
    fitsCode C d b [] = true := by
  exact ⟨rfl,rfl⟩

end PayPackedTests
