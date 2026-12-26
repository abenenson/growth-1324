import Growth1324.Upper.Check.Rows.Tables.BoundFromRows

namespace PayAbsolute
open Assembly Signed Folded.Order.Arithmetic BoundaryParts RowSource

def packAbs (s : ℕ) (f : Packed.Vec) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | q+1, j => f j + Packed.base s * packAbs s f q (j+1)

theorem packAbs_eq (s : ℕ) (f : Packed.Vec) (q j : ℕ) :
    packAbs s f q j = Packed.pack s q (fun i => f (j+i)) := by
  induction q generalizing j with
  | zero => rfl
  | succ q ih =>
    rw [packAbs,Packed.pack,ih]
    simp only [Nat.add_assoc,Nat.add_comm 1,Nat.add_zero]

theorem from_zero (s : ℕ) (f : Packed.Vec) (q : ℕ) :
    packAbs s f q 0 = Packed.pack s q f := by
  simp only [packAbs_eq,Nat.zero_add]

def wholeAbs (s m : ℕ) (p : Pattern) (b : Square) : Bool :=
  decide (b.tags = p.tags ∧
    b.input = packAbs s (Packed.mirror m b.fields) (2*m) 0 + p.high * b.high ∧
    (b.offsets : ℤ) = p.offsets)

theorem whole_eq (s m : ℕ) (p : Pattern) (b : Square) :
    wholeAbs s m p b = whole s m p b := by
  simp only [wholeAbs,whole,from_zero]

variable {n : ℕ}

def patternAbs (D : Tier n) : Pattern :=
  let s := 30+D.pack.a
  ⟨reflected D.m, Packed.base (s*(2*D.m)),
    packAbs s (fun _ => Packed.base (s-1)) (2*D.m+2*D.m-1) 0⟩

theorem pattern_eq (D : Tier n) : patternAbs D = pattern D := by
  simp only [patternAbs,pattern,from_zero]

variable (D : Deck n) (upper : Fin n → Fin 8 → ℤ)

def onRow (p : Pattern) (i : Fin (n*8)) : Bool :=
  let a := D.table.get i
  let z := (rankRow n).symm i
  let s := 30+D.pack.a
  SliceGuard.ceilPair D.t (budget a) (upper z.2 z.1)
    (Folded.Order.digit D.pack (D.word z.2) (Folded.Order.index D.pack (2*D.m) z.1))
    (fun y => wholeAbs s D.m p a.square && compareSquare a.square s D.m y)

theorem onRow_eq : onRow D upper (patternAbs (tier D)) = onBudget D upper (pattern (tier D)) := by
  funext i
  simp only [onRow,onBudget,whole_eq,pattern_eq]

end PayAbsolute
