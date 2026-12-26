import Growth1324.Upper.Check.Basis.SharedSiteTestSound

/-! Small invented cases for the shared test. Every site has the feature row (1,1,0,0,0,0,0) and
every weight is one half, so step t carries the share 2^-(t+1) and the last two are equal. Only
coordinate 0 of a basis row is used. Each changed evaluator accepts a case that the right one
refuses, so none of the changes is harmless. -/
namespace ShareControls
open ExtraShare ExactGap

def one : Row := ⟨1,1,0,0,0,0,0⟩
def zero : Row := ⟨0,0,0,0,0,0,0⟩
def half (_ : Fin 11) : ℕ := 536870912
def s : Frame := frame one (fun _ => one) half

/-- A basis row with value v at coordinate 0, with the bias 2^63. -/
def low (v : ℕ) : Row := ⟨9223372036854775808+v,9223372036854775808,9223372036854775808,
  9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808⟩

def flat (v : ℕ) (top : Row) : Entry :=
  ⟨7,1,low v,low v,low v,low v,low v,low v,low v,top⟩

/-- Equality at reserve 7, where `X` is 1. One unit less in `R` is refused. -/
theorem tight :
    column s (flat (2^40) (low (2^40))) = true ∧
    column s (flat (2^40) (low (2^40-1))) = false ∧
    cell s (flat (2^40) (low (2^40-1))) (Nat.mul (A*2^40).toNat (Q^10).toNat) 7
      (low (2^40-1)) s.k1 = false ∧
    ExtraZ.entry 40 1 (2^40) (Q^10*2^40) = true ∧
    ExtraZ.entry 40 1 (2^40-1) (Q^10*(2^40-1)) = false := by
  decide +kernel

/-- One unit more in `X` is refused as well. -/
theorem numerator :
    column (frame ⟨1,2,0,0,0,0,0⟩ (fun _ => one) half) (flat (2^40) (low (2^40))) = false := by
  decide +kernel

/-- Reserve 3 with a large value in row 7, which only the saturated steps read. -/
def high : Entry := ⟨8,0,low 0,low 0,low 0,low 1,low 0,low 0,low 0,low 100⟩

theorem saturated : cell s high 0 3 high.r3 s.k1 = false := by decide +kernel

/-- The reserve is not raised, so every step reads row 2. -/
theorem not_raised :
    cell s { high with r3 := high.r2, r4 := high.r2, r5 := high.r2, r7 := high.r2 } 0 3 high.r3
      s.k1 = true := by
  decide +kernel

/-- The reserve stops at 6, so the saturated steps read row 5. -/
theorem cap_six : cell s { high with r7 := high.r5 } 0 3 high.r3 s.k1 = true := by
  decide +kernel

/-- The saturated rows of reserve 3 are left out. -/
theorem tail_missing : cell { s with t4 := zero } high 0 3 high.r3 s.k1 = true := by
  decide +kernel

/-- Reserve 3 with a large value in row 2, which only the first close reads. -/
def below : Entry := ⟨8,0,low 0,low 0,low 100,low 1,low 0,low 0,low 0,low 0⟩

theorem step_down :
    cell s below 0 3 below.r3 s.k1 = false ∧
    cell s { below with r2 := below.r3, r3 := below.r4, r4 := below.r5, r5 := below.r6 } 0 3
      below.r3 s.k1 = true := by
  decide +kernel

/-- Reserve 4 between the shares 1/8 and 1/16 of row 7. -/
def between : Entry := ⟨8,0,low 0,low 0,low 0,low 0,low 1,low 0,low 0,low 16⟩

theorem tails_exchanged :
    cell s between 0 4 between.r4 s.k1 = false ∧
    cell { s with t3 := s.t4, t4 := s.t3 } between 0 4 between.r4 s.k1 = true := by
  decide +kernel

/-- Reserve 0 reads no row at its first step. Treating it like reserve 1 refuses a good
case. -/
def bottom : Entry := ⟨8,0,low 1,low 0,low 0,low 0,low 0,low 0,low 0,low 100⟩

theorem first_step :
    cell s bottom 0 0 bottom.r0 s.k0 = true ∧ cell s bottom 0 1 bottom.r0 s.k1 = false := by
  decide +kernel

/-- A feature below the bias is refused before any sum. -/
theorem negative_feature :
    (Row.over ⟨4398046511104,4398046511104,4398046511104,4398046511104,4398046511104,
      4398046511104,4398046511104⟩ = true) ∧
    (Row.over ⟨4398046511104,4398046511104,4398046511104,4398046511104,4398046511104,
      4398046511104,4398046511103⟩ = false) := by
  decide +kernel

end ShareControls
