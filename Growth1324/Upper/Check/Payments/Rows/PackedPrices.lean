import Growth1324.Upper.Check.Payments.Rows.SignedFields
namespace PayPack

/-- Signed value and a scalar absolute bound for each field. -/
abbrev Cell := ℤ × ℤ

def Tracks (s n : ℕ) (c : Cell) (f : Packed.Vec) :=
  c.1 = Packed.pack s n f ∧ ∀ i, i < n → |f i| ≤ c.2

def Ones (s n : ℕ) (o : ℤ) := o = Packed.pack s n (fun _ => 1)

def times (a : ℤ) (c : Cell) : Cell := (a*c.1,|a| * c.2)
def minus (c d : Cell) : Cell := (c.1-d.1,c.2+d.2)
def constant (o a : ℤ) : Cell := (a*o,|a|)

variable {s n t : ℕ} {o : ℤ} {c d : Cell} {f g : Packed.Vec}

theorem timesSpec (a : ℤ) (h : Tracks s n c f) :
    Tracks s n (times a c) (fun i => a*f i) := by
  refine ⟨?_,fun i hi => ?_⟩
  · rw [Packed.pack_mul,← h.1]; rfl
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.2 i hi) (abs_nonneg _)

theorem minusSpec (h : Tracks s n c f) (k : Tracks s n d g) :
    Tracks s n (minus c d) (fun i => f i - g i) := by
  refine ⟨?_,fun i hi => (abs_sub _ _).trans (add_le_add (h.2 i hi) (k.2 i hi))⟩
  change c.1 - d.1 = _
  rw [h.1,k.1]
  simp only [sub_eq_add_neg,← neg_one_mul (g _),Packed.pack_add,Packed.pack_mul]
  ring

theorem constPack (h : Ones s n o) (a : ℤ) :
    a*o = Packed.pack s n (fun _ => a) := by
  rw [show o = _ from h,← Packed.pack_mul]
  simp only [mul_one]

theorem constSpec (h : Ones s n o) (a : ℤ) :
    Tracks s n (constant o a) (fun _ => a) := by
  exact ⟨constPack h a,fun _ _ => le_rfl⟩

def safe (t : ℕ) (c : Cell) := decide (c.2 < Packed.base t)
def test (t : ℕ) (o : ℤ) (c : Cell) := safe t c && sign c.1 (Packed.base t * o)

theorem testIff (ho : Ones (t+1) n o) (h : Tracks (t+1) n c f) :
    test t o c = true ↔ safe t c = true ∧ ∀ i, i < n → 0 ≤ f i := by
  rw [test,Bool.and_eq_true]
  exact and_congr_right fun ok =>
    (signIff h.1 (constPack ho _) fun i hi =>
      lt_of_le_of_lt (h.2 i hi) (of_decide_eq_true ok)).2

open FreeRound Finset
abbrev Row := Fin 26 → Cell

/-- Bias is removed once after summing the signed products. -/
def mix (o β : ℤ) (r : Row) (v : Vec) : Cell :=
  ((∑ j, v j * (r j).1) - (∑ j, v j)*β*o, ∑ j, |v j| * (r j).2)

def ColumnsFit (s n : ℕ) (β : ℤ) (r : Row) (a : ℕ → Vec) :=
  ∀ j, (r j).1 = Packed.pack s n (fun i => a i j + β) ∧
    ∀ i, i < n → |a i j| ≤ (r j).2

theorem packSum (s n : ℕ) (a : ℕ → Vec) :
    (∑ j, Packed.pack s n (fun i => a i j)) = Packed.pack s n (fun i => ∑ j, a i j) := by
  induction n generalizing a with
  | zero => simp [Packed.pack]
  | succ n ih =>
    simp only [Packed.pack,sum_add_distrib,← mul_sum,ih (fun i => a (i+1))]
/-- For packed unit and feature columns satisfying `Ones` and `ColumnsFit`, `mix` tracks the rowwise dot products. -/
theorem mixSpec {β : ℤ} {r : Row} {a : ℕ → Vec}
    (ho : Ones s n o) (h : ColumnsFit s n β r a) (v : Vec) :
    Tracks s n (mix o β r v) (fun i => dot v (a i)) := by
  constructor
  · have eq := packSum s n (fun i j => v j * (a i j + β))
    simp only [Packed.pack_mul] at eq
    simp only [mix,fun j => (h j).1,eq]
    simp only [mul_add,sum_add_distrib,← sum_mul,Packed.pack_add,← constPack ho,
      add_sub_cancel_right,dot]
  intro i hi
  dsimp only [dot,mix]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((h j).2 i hi) (abs_nonneg _)

end PayPack
