import Growth1324.Upper.Check.Walks.ShiftedFields

namespace ExtraWalk
open ExactGap Signed Contour ScanToken

variable {n : ℕ} (e : Site ≃ Fin n) (q : Weights)

def close (f : Reserve n → ℤ) (z : Floor.R × State) : ℤ :=
  match Floor.dec z.1 with
  | none => 0
  | some r => f (r,e (finish z.2))

def accumR (f : Reserve n → ℤ) : ℕ → Floor.R × State → ℤ
  | 0, z => close e f z
  | k+1, z => (Q-num q z.2) * close e f z * Q^k +
      num q z.2 * accumR f k (Floor.inc z.1,advance z.2)

theorem actScale {ι : Type} (v : ι → ℚ) (a : ℚ) (r : Signed.Row ι) :
    act v (scale a r) = a * act v r := by
  induction r with
  | nil => simp [scale,act]
  | cons p r ih =>
    obtain ⟨j,w⟩ := p
    change a*w*v j + act v (scale a r) = a * (w*v j + act v r)
    rw [ih,mul_add,mul_assoc]

theorem actPut (f : Reserve n → ℤ) (S a : ℚ) (z : Floor.R × State)
    (r : Signed.Row (Reserve n)) :
    act (fun w => (f w : ℚ) / S) (put ((Scan.reserveMachine e (bias q)).dest z) a r) =
      a * ((close e f z : ℚ) / S) + act (fun w => (f w : ℚ) / S) r := by
  cases h : Floor.dec z.1 <;> simp [Scan.reserveMachine,close,h,put,act]

theorem accumR_eq (f : Reserve n → ℤ) (S : ℚ) (hS : 0 < S) (k : ℕ) (z : Floor.R × State) :
    act (fun w => (f w : ℚ) / S) (edges (Scan.reserveMachine e (bias q)) k z) =
      (accumR e q f k z : ℚ) / ((Q : ℚ)^k * S) := by
  induction k generalizing z with
  | zero => rw [edges,actPut,act,accumR,pow_zero,one_mul,one_mul,add_zero]
  | succ k ih =>
    rw [edges,actPut,actScale,ih,accumR,pow_succ]
    have hq := posQ
    dsimp only [Scan.reserveMachine,bias]
    push_cast
    field_simp

end ExtraWalk
