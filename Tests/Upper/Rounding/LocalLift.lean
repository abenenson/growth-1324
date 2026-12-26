import Growth1324.Upper.Rounding.Error.LocalLift

/-! Symbolic boundary and mutation checks for the local lift. -/
noncomputable section
namespace Folded.Error

theorem endpoint :
    Weight (3/4) 805306368 ∧
    (1/2 : ℝ) + (3/4)*(41/16) + (1-3/4)*(9/16) = 41/16 := by
  norm_num [Weight]

theorem parser_rejects_endpoint (b : Scan.Bias) (a : Contour.State → ℕ)
    (s : Contour.State) (bad : a s = 805306368) : ¬ Parsed b a := by
  intro h
  have hi := (h s).2
  norm_num [bad,Packed.Q] at hi

theorem outside :
    (41/16 : ℝ) < 1/2 + (19/25)*(41/16) + (1-19/25)*(9/16) := by
  norm_num

theorem input_too_large :
    (41/16 : ℝ) < 1/2 + (3/4)*(41/16) + (1-3/4)*(10/16) := by
  norm_num

/-- Nearest mixing alone admits a spurious fixed value at a strictly legal weight. -/
theorem loop_rejects_mix :
    Packed.rd 30 .nearest (Packed.mix 671088640 1 0) = 1 ∧
    ¬ Rule True 671088640 1 0 1 := by
  exact ⟨by decide, fun h => (by decide : (1:ℤ) ≠ 0) (h.1 trivial)⟩

theorem saturated_sources :
    [0,1,2,3,4,5,6].map closeSource = [0,1,2,3,4,5,7] ∧
    takeClose (fun r => (r.val : ℤ)) 7 ≠ (6:ℤ) := by
  decide

theorem killed_input :
    ¬ Rule False 536870912 0 (takeClose (fun _ => (2:ℤ)) 0) 1 := by
  intro h
  exact (by decide : (1:ℤ) ≠ Packed.rd 30 .nearest (Packed.mix 536870912 0 0))
    (h.2 id)

theorem changed_open :
    Rule False 536870912 2 0 1 ∧ ¬ Rule False 536870912 3 0 1 := by
  exact ⟨⟨False.elim, fun _ => by decide⟩, fun h =>
    (by decide : (1:ℤ) ≠ Packed.rd 30 .nearest (Packed.mix 536870912 3 0)) (h.2 id)⟩

theorem signed_ties :
    Packed.rd 1 .nearest (-3) = -1 ∧ Packed.rd 1 .nearest 3 = 2 ∧
    Packed.rd 1 .down (-3) ≠ Packed.rd 1 .nearest (-3) := by
  decide

theorem shift_zero (x : ℤ) :
    Packed.delta 0 .nearest = 0 ∧ Packed.rd 0 .nearest x = x := by
  exact ⟨by decide, Packed.zero_shift _ _⟩

theorem post_carry :
    Packed.Fits 3 1 (fun _ => 6) ∧
    ¬ Packed.Fits 3 1 (Packed.adjusted 2 0 (fun _ => .nearest) (fun _ => 6)) := by
  constructor
  · intro _ _
    change 0 ≤ (6:ℤ) ∧ (6:ℤ) < Packed.base 3
    decide
  intro h
  have bad := (h 0 (by decide)).2
  exact (by decide : ¬ Packed.adjusted 2 0 (fun _ => .nearest) (fun _ => 6) 0 <
    Packed.base 3) bad

theorem wrong_coefficient : ¬ Coefficient 0 1 := by
  intro h
  have bad := coefficient_error h
  norm_num at bad

theorem wrong_product :
    ¬ Product (fun _ : Unit => 0) (fun _ => 0) 1 := by
  intro h
  have bad := product_error (by simp) h
  norm_num [err, dot] at bad

theorem wrong_ceiling : ¬ Ceiling (1/2^51) 0 := by
  intro h
  have bad := (encloses h).2
  norm_num [units] at bad

theorem alpha_sensitive :
    combine (2^30) 0 ≠ Packed.rd 30 .nearest ((Packed.base 30 - 424128021) * 2^30) := by
  decide

theorem misplaced_mirror :
    Packed.squareRead 8 1 (1 + 256 * 2) 8421504 ≠ 2 * Packed.squares 1 (fun _ => 1) := by
  decide

theorem no_zero_margin :
    ¬ Test (fun _ : Unit => 2^20) 1 ∧ ¬ Test (fun _ : Unit => 0) 0 := by
  norm_num [Test]

theorem square_edge :
    Test (fun _ : Unit => 786432) 1 ∧ ¬ Test (fun _ : Unit => 786433) 1 := by
  norm_num [Test]

theorem dimensions :
    Fintype.card (Fin 14 ⊕ Fin 8 × Fin 20) = 174 ∧
    Fintype.card (Fin 12 ⊕ Fin 8 × Fin 10) = 92 ∧
    Fintype.card (Fin 20 ⊕ Fin 20) = 40 := by
  norm_num

theorem wrong_scale :
    ¬ ((174:ℝ) * (3/2^50)^2 ≤ allowance^2) ∧
    (174:ℝ) * (3/2^20)^2 ≤ (1/4)^2 := by
  norm_num [allowance]

end Folded.Error
