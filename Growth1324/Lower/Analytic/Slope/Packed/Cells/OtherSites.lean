module

public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.EmptyLabel
public import Growth1324.Lower.Analytic.Slope.Rows.SiteConstants

/-! # The interval cells of the two other sites

No kernel evaluation happens here. The checks are in the folders `RedRoot`, `UndepthedZero`,
`DepthedZero` and `EmptyLabels` of `Growth1324.Lower.Data.Facts.Constants`. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest
noncomputable section

def flatF : Frame (Ser 19 Num) := frameOf Det.con (Det.var scaleData.flat.cell)
def deepF : Frame (Ser 1 Num) := frameOf Det.con (Det.var scaleData.deep.cell)

/-- Equality of the ten constants of a length. -/
def samePar (a b : Par) : Bool :=
  Nat.beq a.N b.N && (Nat.beq a.ones b.ones && (Nat.beq a.two b.two && (Nat.beq a.half b.half &&
    (Nat.beq a.back b.back && (Nat.beq a.mask b.mask && (Nat.beq a.high b.high && (Nat.beq a.top b.top &&
      (Nat.beq a.ext b.ext && Nat.beq a.neg b.neg))))))))

theorem samePar_eq {a b : Par} (h : samePar a b = true) : a = b := by
  simp only [samePar,Bool.and_eq_true] at h
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  cases a
  cases b
  rw [Par.mk.injEq]
  exact ⟨Nat.eq_of_beq_eq_true h₀,Nat.eq_of_beq_eq_true h₁,Nat.eq_of_beq_eq_true h₂,Nat.eq_of_beq_eq_true h₃,
    Nat.eq_of_beq_eq_true h₄,Nat.eq_of_beq_eq_true h₅,Nat.eq_of_beq_eq_true h₆,Nat.eq_of_beq_eq_true h₇,
    Nat.eq_of_beq_eq_true h₈,Nat.eq_of_beq_eq_true h₉⟩

/-- One entry of `last` and one of `whole`. Each test takes a single key `f`,
and `last_all` and `whole_all` combine the entry checks. -/
def lastAt {n : ℕ} (F : Frame (Ser n Num)) (z : Kit) (f : Four) : Bool :=
  entryOk n (F.last (lastCells f)) (deadLast f) (look f z.last)
def wholeAt {n : ℕ} (F : Frame (Ser n Num)) (z : Kit) (f : Four) : Bool :=
  entryOk n ((F.whole (wholeCells f)).scale F.t) (deadWhole f) (look f z.whole)

/-- The entries that must belong to zero prices. -/
def deadAt {n : ℕ} (F : Frame (Ser n Num)) (z : Kit) : Bool :=
  lastAt F z ⟨0,0,0,0⟩ && (wholeAt F z ⟨0,0,0,0⟩ && wholeAt F z ⟨1,0,0,0⟩)

theorem last_all {n : ℕ} {F : Frame (Ser n Num)} {z : Kit} (h₀ : deadAt F z = true)
    (h₁ : lastAt F z ⟨1,0,0,0⟩ = true) (h₂ : lastAt F z ⟨0,1,0,0⟩ = true) (h₃ : lastAt F z ⟨0,0,1,0⟩ = true)
    (h₄ : lastAt F z ⟨0,0,0,1⟩ = true) (h₅ : lastAt F z ⟨0,1,1,1⟩ = true) : lastOk n F z = true := by
  simp only [deadAt,Bool.and_eq_true] at h₀
  change (lastAt F z ⟨0,0,0,0⟩ && (lastAt F z ⟨1,0,0,0⟩ && (lastAt F z ⟨0,1,0,0⟩ && (lastAt F z ⟨0,0,1,0⟩ &&
    (lastAt F z ⟨0,0,0,1⟩ && (lastAt F z ⟨0,1,1,1⟩ && true)))))) = true
  rw [h₀.1,h₁,h₂,h₃,h₄,h₅]
  rfl

theorem whole_all {n : ℕ} {F : Frame (Ser n Num)} {z : Kit} (h₀ : deadAt F z = true)
    (h₂ : wholeAt F z ⟨0,1,0,0⟩ = true) (h₃ : wholeAt F z ⟨0,0,1,0⟩ = true)
    (h₄ : wholeAt F z ⟨0,0,0,1⟩ = true) (h₅ : wholeAt F z ⟨0,1,1,1⟩ = true) : wholeOk n F z = true := by
  simp only [deadAt,Bool.and_eq_true] at h₀
  change (wholeAt F z ⟨0,0,0,0⟩ && (wholeAt F z ⟨1,0,0,0⟩ && (wholeAt F z ⟨0,1,0,0⟩ && (wholeAt F z ⟨0,0,1,0⟩ &&
    (wholeAt F z ⟨0,0,0,1⟩ && (wholeAt F z ⟨0,1,1,1⟩ && true)))))) = true
  rw [h₀.2.1,h₀.2.2,h₂,h₃,h₄,h₅]
  rfl

/-- The inverse of the red divisor without its zero, at the red root. -/
def redInv (n : ℕ) (z : Kit) : Bool :=
  covers n (n-1) (zeroDiv (⟨[0,1]⟩ : Ser n Num) (rootFrame n).red.div).co z.idiv

/-- The inverse of the red divisor at a marker where it is not zero. -/
def farInv (n : ℕ) (F : Frame (Ser n Num)) (z : Kit) : Bool :=
  safeB (F.red.div.co 0) && covers n n ((1 : Ser n Num)/F.red.div).co z.idiv

end
end Domino.Motif.Eight.Arith.Pack
