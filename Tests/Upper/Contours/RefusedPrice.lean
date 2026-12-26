import Growth1324.Upper.Check.Contours.Production.SharedFacts

/-! One altered price is refused in contour chunk 25. -/
namespace RealWalk

/-- The table with one other price. -/
noncomputable def reprice (c v : ℕ) : Table :=
  { real with price := fun d => if Nat.beq d c then v else real.price d }

/-- The price of state 6581 is 41866585756. At 6581 the test passes at 41866585098 and fails one unit below. -/
theorem altered25 :
    real.price (codeOf (real.node 6581)) = 41866585756 ∧
    good (reprice (codeOf (real.node 6581)) 41866585098) (qOf (real.node 10)) 6581 = true ∧
    good (reprice (codeOf (real.node 6581)) 41866585097) (qOf (real.node 10)) 6581 = false := by
  decide +kernel

theorem refused25 : part (reprice (codeOf (real.node 6581)) 41866585097) 6528 64 = false := by
  decide +kernel

end RealWalk
