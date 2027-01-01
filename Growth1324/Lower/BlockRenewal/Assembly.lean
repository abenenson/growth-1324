module

public import Growth1324.Lower.BlockRenewal.Primitive

@[expose] public section

/-! Assemble a list without a leading untouched block. Each primitive
owns exactly the consecutive untouched blocks that follow it. -/
namespace Growth1324.Lower.BlockRenewal
open TreeGaps DecoratedStacks
open scoped ENNReal
noncomputable section
variable {D : Library} {Q : Test D} {r : ℝ}

abbrev Part (Q : Test D) := Realization Q × List (Block D)
def source (a : Part Q) := a.1.X.block

def blanks : List (Block D) → Board D → Board D
  | [], b => b
  | a :: l, b => (Board.blank a).cat (blanks l b)

def assemble : List (Part Q) → Board D
  | [] => .empty D
  | a :: l => a.1.board.cat (blanks a.2 (assemble l))

theorem blanks_x (l : List (Block D)) (b : Board D) : (blanks l b).x = b.x := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem assemble_x (l : List (Part Q)) : (assemble l).x = glue (l.map source) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a.1.board.x ++ (blanks a.2 (assemble l)).x = (source a).val ++ glue (l.map source)
    rw [blanks_x, ih]
    rfl

theorem assemble_nil {l : List (Part Q)} (h : assemble l = .empty D) : l = [] := by
  have x := congrArg Board.x h
  rw [assemble_x] at x
  simpa using glue_nil x

theorem starts {l : List (Part Q)} {a : Block D} {b : Board D} :
    assemble l ≠ (Board.blank a).cat b := by
  intro h
  cases l with
  | nil =>
    have e : [] = a :: b.y := congrArg Board.y h
    cases e
  | cons c l =>
    have e := (Board.peel c.1.atomic (Board.blank_atomic a) h).1
    exact c.1.X.block.property.1 (congrArg Board.x e)

theorem blanks_unique {a b : List (Block D)} {l k : List (Part Q)}
    (h : blanks a (assemble l) = blanks b (assemble k)) :
    a = b ∧ assemble l = assemble k := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,h⟩
    | cons _ _ => exact (starts h).elim
  | cons x a ih =>
    cases b with
    | nil => exact (starts h.symm).elim
    | cons y b =>
      rw [blanks, blanks] at h
      obtain ⟨e,f⟩ := Board.peel (Board.blank_atomic x) (Board.blank_atomic y) h
      have g : [x] = [y] := congrArg Board.y e
      obtain ⟨rfl,rfl'⟩ := ih f
      exact ⟨by rw [(List.cons.inj g).1],rfl'⟩

theorem assemble_inj : Function.Injective (assemble (Q := Q)) := by
  intro l k h
  induction l generalizing k with
  | nil => exact (assemble_nil h.symm).symm
  | cons a l ih =>
    cases k with
    | nil => exact assemble_nil h
    | cons b k =>
      rw [assemble, assemble] at h
      obtain ⟨e,f⟩ := Board.peel a.1.atomic b.1.atomic h
      obtain ⟨g,j⟩ := blanks_unique f
      rw [Prod.ext (Realization.injective e) g, ih j]

theorem blanks_legal (l : List (Block D)) {b : Board D} (h : b.legal) : (blanks l b).legal := by
  induction l with
  | nil => exact h
  | cons a l ih => exact Board.cat_legal (Board.blank_legal a) ih

theorem assemble_legal (h : Excludes Q) (l : List (Part Q)) : (assemble l).legal := by
  induction l with
  | nil => exact legal_one_side ⟨rfl,rfl⟩ (.inl rfl)
  | cons a l ih => exact Board.cat_legal (a.1.legal h) (blanks_legal _ ih)

def Board.bill (r : ℝ) (u : Block D → ℝ≥0∞) (a : Board D) :=
  ENNReal.ofReal (B r a.x) * (ENNReal.ofReal (V r a.x (glue a.y) a.s) * pay u a.y)

def price (r : ℝ) (u : Block D → ℝ≥0∞) (a : Part Q) :=
  a.1.board.bill r u * pay u a.2

theorem B_append (r : ℝ) (F G : Forest) : B r (F ++ G) = B r F * B r G := by
  simp only [B, size_append, List.length_append, Nat.mul_add, pow_add, div_mul_div_comm]

theorem bill_cat (hr : 0 < r) (hr' : r < 1) (u : Block D → ℝ≥0∞)
    {a b : Board D} (ha : a.legal) (hb : b.legal) :
    (a.cat b).bill r u = a.bill r u * b.bill r u := by
  have j := join_iff.mpr ha.1
  unfold Board.bill
  rw [Board.cat_V (a := a) j b (join_iff.mpr hb.1) hr',
    ENNReal.ofReal_mul (V_pos hr' j).le]
  simp only [Board.cat, B_append, ENNReal.ofReal_mul (B_pos hr hr' _).le, pay_append]
  ac_rfl

theorem bill_empty (hr : r < 1) (u : Block D → ℝ≥0∞) :
    (Board.empty D).bill r u = 1 := by
  have j : (Board.empty D).joined := ⟨rfl,rfl⟩
  rw [Board.bill, V_exterior hr j (.inl rfl)]
  simp [Board.empty, B, size, pay]

theorem bill_blanks (hr : 0 < r) (hr' : r < 1) (u : Block D → ℝ≥0∞)
    (l : List (Block D)) {b : Board D} (h : b.legal) :
    (blanks l b).bill r u = pay u l * b.bill r u := by
  induction l with
  | nil => exact (one_mul _).symm
  | cons a l ih =>
    have e : (Board.blank a).bill r u = u a := by
      rw [Board.bill, V_exterior hr' (Board.blank_atomic a).1 (.inl rfl)]
      simp [Board.blank, B, size, pay]
    rw [blanks, bill_cat hr hr' u (Board.blank_legal a) (blanks_legal _ h), e, ih,
      pay_cons, mul_assoc]

theorem bill_assemble (hr : 0 < r) (hr' : r < 1) (h : Excludes Q)
    (u : Block D → ℝ≥0∞) (l : List (Part Q)) :
    (assemble l).bill r u = pay (price r u) l := by
  induction l with
  | nil => exact bill_empty hr' u
  | cons a l ih =>
    rw [assemble, bill_cat hr hr' u (a.1.legal h) (blanks_legal _ (assemble_legal h l)),
      bill_blanks hr hr' u _ (assemble_legal h l), ih, pay_cons, price, mul_assoc]

end
end Growth1324.Lower.BlockRenewal
