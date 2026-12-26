import Growth1324.Upper.Rounding.Dyadic.ReflectedSquare

/-! Upward potential, actual boundary checkpoint, and reflected square on one row. -/
namespace Folded.Order.Arithmetic
open Contour Error Signed

structure BudgetRow where
  value : Slice
  returned : Slice
  block : Square

def amount (t : ℕ) (r : BudgetRow) := result r.value t

variable {m n : ℕ} {L : Type} (idx : Fin m ≃ L)
    (P : Plan) (e : Site ≃ Fin n) (B : Book) (tree : Tree)

/-- Each checked addition selects its own lane of the very word being squared.
The width leaves room at 2*m for the upward lane selected by gate8 or gate1. -/
def placement (S : L → Boundary) (r : BudgetRow) : Bool :=
  decide (2*m < P.w ∧ ∀ j : Fin m,
    (S (idx j)).sumWord.lane = j.val ∧ (S (idx j)).sumWord.stride = 30+P.a ∧
    (S (idx j)).sumWord.count = P.w ∧ (S (idx j)).sumWord.input = r.block.input ∧
    (S (idx j)).sumWord.fields (2*m-1-j.val) = r.block.fields j.val)

def rowOK (t w : ℕ) (p u : ℤ) (X : L → ℤ) (r : BudgetRow) : Bool :=
  upOK r.value t p && upOK r.returned 30 (scaledToken u) &&
    squareOK idx X r.block (30+P.a) w (net (amount t r) r.returned)

def gate8 (t w : ℕ) (c : Table (Fin 8) (Fin 26)) (X : Reserve n → L → ℤ)
    (word : Fin n → ℕ) (rows : Reserve n → BudgetRow) : Bool :=
  decide (channel8 P e B tree (2*m) .up (fun z => amount t (rows z)) = true ∧
    ∀ i : Fin n, checkpoint P e tree (next8 P) i (word i) = true ∧
      ∀ a : Fin 8, rowOK idx P t w (numerator e B (c a) i)
        (digit P (word i) (index P (2*m) a)) (X (a,i)) (rows (a,i)) = true)

def gate1 (t w : ℕ) (c : Fin 26 → ℤ) (X : Fin n → L → ℤ)
    (word : Fin n → ℕ) (rows : Fin n → BudgetRow) : Bool :=
  decide (channel1 P e B tree (2*m) .up (fun i => amount t (rows i)) = true ∧
    ∀ i : Fin n, checkpoint P e tree (next1 P) i (word i) = true ∧
      rowOK idx P t w (numerator e B c i)
        (digit P (word i) (2*m)) (X i) (rows i) = true)

variable {B : Book} {tree : Tree} {t w : ℕ} {word : Fin n → ℕ}
    (h : check B tree = true)

/-- Keep the integer threshold and the exact test together for the final clients. -/
def Passed {I : Type} (V : Vec I) (Y U : I → ℤ) (X : I → L → ℤ)
    (rows : I → BudgetRow) (w : ℕ) : Prop :=
  ∀ i, Ceiling (V i) (Y i) ∧
    squareOK idx (X i) (rows i).block (30+P.a) w (rawSlack (Y i) (U i)) = true

theorem row_pass {p u : ℤ} {X : L → ℤ} {r : BudgetRow} {v : ℝ}
    (hp : Rep (50+t) p v) (ok : rowOK idx P t w p u X r = true) :
    Ceiling v (amount t r) ∧
    squareOK idx X r.block (30+P.a) w (rawSlack (amount t r) u) = true := by
  rw [rowOK, Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨hc,hu⟩,hs⟩ := ok
  rw [net_eq _ hu] at hs
  exact ⟨potential_ceiling hp hc,hs⟩

theorem rows8 {c : Table (Fin 8) (Fin 26)} {X : Reserve n → L → ℤ}
    {rows : Reserve n → BudgetRow} (ok : gate8 idx P e B tree t w c X word rows = true) :
    channel8 P e B tree (2*m) .up (fun z => amount t (rows z)) = true ∧
    Passed idx P (fun z : Reserve n => potential e B t (c z.1) z.2)
      (fun z => amount t (rows z)) (fun z => out8 P h (2*m) z.1 (Scan.init e z.2)) X rows w := by
  unfold gate8 at ok
  obtain ⟨up,checks⟩ := of_decide_eq_true ok
  refine ⟨up,?_⟩
  rintro ⟨a,i⟩
  have row := row_pass idx P (potential_rep e B t (c a) i) ((checks i).2 a)
  simp only [out8, checkpoint_eq P e h (next8 P) i _ (checks i).1]
  exact row

theorem rows1 {c : Fin 26 → ℤ} {X : Fin n → L → ℤ}
    {rows : Fin n → BudgetRow} (ok : gate1 idx P e B tree t w c X word rows = true) :
    channel1 P e B tree (2*m) .up (fun i => amount t (rows i)) = true ∧
    Passed idx P (potential e B t c) (fun i => amount t (rows i))
      (fun i => out1 P h (2*m) (Scan.init e i)) X rows w := by
  unfold gate1 at ok
  obtain ⟨up,checks⟩ := of_decide_eq_true ok
  refine ⟨up,?_⟩
  intro i
  simp only [out1, checkpoint_eq P e h (next1 P) i _ (checks i).1]
  exact row_pass idx P (potential_rep e B t c i) (checks i).2

variable {I : Type} [Fintype L] {V : Vec I} {Y U : I → ℤ}
    {X : I → L → ℤ} {rows : I → BudgetRow}

theorem tested (ok : Passed idx P V Y U X rows w) (i : I) :
    Test (X i) (rawSlack (Y i) (U i)) := by
  exact ((square_iff idx (X i) (rows i).block _).mp (ok i).2).2

def Bounds (V : Vec I) (Y U : I → ℤ) (X : I → L → ℤ) (F : Mat I L)
    (K : Kernel I) : Prop :=
  ∀ i, ⌈(2:ℝ)^50 * V i⌉ = Y i ∧ 1 ≤ rawSlack (Y i) (U i) ∧
    length (fun k => Error.decode (X i k)) + allowance ≤ units (rawSlack (Y i) (U i)) ∧
    length (F i) ≤ units (rawSlack (Y i) (U i)) ∧
    units (rawSlack (Y i) (U i)) ≤ slack alpha K V i ∧ 0 < slack alpha K V i

theorem bounds_of (ok : Passed idx P V Y U X rows w) (F : Mat I L) (K : Kernel I)
    (dim : Fintype.card L ≤ 174) (tick : ∀ i k, err (F i k) (X i k) ≤ 3)
    (low : ∀ i, units (rawSlack (Y i) (U i)) ≤ slack alpha K V i) :
    Bounds V Y U X F K := by
  intro i
  obtain ⟨ce,sq⟩ := ok i
  obtain ⟨hs,ht⟩ := quarter idx _ _ sq
  refine ⟨unique_ceiling ce,hs,ht,norm_bound idx _ _ sq dim _ (tick i),low i,?_⟩
  apply lt_of_lt_of_le _ (low i)
  unfold units
  exact div_pos (by exact_mod_cast (show 0 < rawSlack (Y i) (U i) by omega)) (by norm_num)

end Folded.Order.Arithmetic
