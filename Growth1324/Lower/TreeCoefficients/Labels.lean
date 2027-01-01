module

public import Growth1324.Lower.TreeCoefficients.Sound

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open BlockRenewal MaskedJoins
open scoped ENNReal Classical
noncomputable section

structure Listing (α : Type) where
  xs : List α
  unique : xs.Nodup
  covers : ∀ i, i ∈ xs

abbrev Address (B : Library) := ℚ ⊕ Key B

/-- The labels have rational literals and explicit output/input symbol keys.
The two inversions are macros whose operand lists are checked separately. -/
inductive Label (B : Library)
  | input (i : Index B)
  | param (j : Address B)
  | add (x y : Label B)
  | mul (x y : Label B)
  | geom (discounted : Bool)

variable {B : Library} {α : Type}
namespace Label

def lit (q : ℚ) : Label B := .param (.inl q)
def scale (q : ℚ) (x : Label B) : Label B := .mul (lit q) x
def guard (P : Prop) (x : Label B) := if P then x else lit 0
def fold (f : α → Label B) : List α → Label B
  | [] => lit 0
  | i::is => .add (f i) (fold f is)
def sum (l : Listing α) (f : α → Label B) := fold f l.xs

def price (t : Table B) : Address B → ℝ := Sum.elim (fun q => (q : ℝ)) t
def eval (h : ℝ) (t : Table B) (v : Values B) : Label B → ℝ
  | .input i => v i
  | .param j => price t j
  | .add x y => eval h t v x + eval h t v y
  | .mul x y => eval h t v x * eval h t v y
  | .geom b => (1 - arg h v b)⁻¹

variable (h : ℝ) (t : Table B) (v : Values B)

theorem eval_lit (q : ℚ) : (lit q).eval h t v = (q : ℝ) := rfl

theorem eval_fold (f : α → Label B) (l : List α) :
    (fold f l).eval h t v = (l.map fun i => (f i).eval h t v).sum := by
  induction l with
  | nil => simp only [fold, eval_lit, Rat.cast_zero, List.map_nil, List.sum_nil]
  | cons i l ih => rw [fold, eval, ih, List.map_cons, List.sum_cons]

theorem eval_sum [Finite α] (l : Listing α) (f : α → Label B) :
    (sum l f).eval h t v = ∑' i, (f i).eval h t v := by
  let := Fintype.ofFinite α
  have e : l.xs.toFinset = Finset.univ := by ext i; simp [l.covers i]
  rw [sum, eval_fold, ← List.sum_toFinset _ l.unique, e, tsum_fintype]
end Label

def Matches (h : ℝ) (t : Table B) (v : Values B) (x : Label B) (a : ℝ≥0∞) :=
  0 ≤ x.eval h t v ∧ ENNReal.ofReal (x.eval h t v) = a

namespace Matches
variable {h : ℝ} {t : Table B} {v : Values B} {x y : Label B} {a b : ℝ≥0∞}

theorem add (u : Matches h t v x a) (w : Matches h t v y b) :
    Matches h t v (.add x y) (a+b) :=
  ⟨add_nonneg u.1 w.1, by rw [Label.eval, ENNReal.ofReal_add u.1 w.1,u.2,w.2]⟩

theorem mul (u : Matches h t v x a) (w : Matches h t v y b) :
    Matches h t v (.mul x y) (a*b) :=
  ⟨mul_nonneg u.1 w.1, by rw [Label.eval, ENNReal.ofReal_mul u.1,u.2,w.2]⟩

theorem lit {q : ℚ} {z : ℝ} (eq : (q : ℝ) = z) (nz : 0 ≤ z) :
    Matches h t v (.lit q) (ENNReal.ofReal z) := by
  simp only [Matches, Label.eval_lit, eq, nz, and_self]

theorem zero : Matches h t v (.lit 0) 0 := by simp [Matches,Label.eval_lit]

theorem sum [Finite α] (l : Listing α) {f : α → Label B} {g : α → ℝ≥0∞}
    (u : ∀ i, Matches h t v (f i) (g i)) :
    Matches h t v (.sum l f) (∑' i, g i) := by
  let := Fintype.ofFinite α
  rw [Matches,Label.eval_sum,tsum_fintype,tsum_fintype]
  generalize (Finset.univ : Finset α) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ⟨add_nonneg (u i).1 ih.1, by rw [ENNReal.ofReal_add (u i).1 ih.1,(u i).2,ih.2]⟩

end Matches
end
end Growth1324.Lower.TreeCoefficients
