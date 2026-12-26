module

public import Growth1324.Lower.Finite.Prices.Cuts.SharedCuts
public import Growth1324.Lower.Finite.Prices.Cuts.CutConvolution

/-! # Simultaneous extraction over all cuts

Every summand is a nonnegative product of two checked 128-bit
endpoints. For both profile lengths at most 18, the sum over all exponents and cuts fits
in the radix. Thus repeated addresses cannot introduce a carry.
-/
@[expose] public section
namespace Domino.Checker.Direct.Chart
open Finset

variable {m n : ℕ}

def poly (m : ℕ) (x : ℕ → ℕ) := ∑ i ∈ range (m+1), x i * base^i

def factors (m n : ℕ) := range (n+1) ×ˢ (range (m+1) ×ˢ range (m+1))

def Bound (t : Box) := t.lo < cap ∧ t.hi < cap

theorem count (m n : ℕ) : (factors m n).card = (n+1)*((m+1)*(m+1)) := by
  simp [factors]

theorem no_carry (hm : m ≤ 18) (hn : n ≤ 18) {f : ℕ × ℕ × ℕ → ℕ}
    (bound : ∀ t ∈ factors m n, f t ≤ cap*cap) :
    ∑ t ∈ factors m n, f t < base := by
  refine (sum_le_sum bound).trans_lt ?_
  rw [sum_const,smul_eq_mul,count]
  have h : (n+1)*((m+1)*(m+1)) ≤ 19*(19*19) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  exact (Nat.mul_le_mul_right _ h).trans_lt (by decide +kernel)

theorem middle (hm : m ≤ 18) (hn : n ≤ 18) (x y : ℕ → ℕ → ℕ)
    (hx : ∀ v ≤ n, ∀ i ≤ m, x v i < cap) (hy : ∀ v ≤ n, ∀ i ≤ m, y v i < cap) :
    Packed.digit base m (∑ v ∈ range (n+1), poly m (x v) * poly m (y v)) =
      ∑ v ∈ range (n+1), ∑ i ∈ range (m+1), x v i * y v (m-i) := by
  let f (t : ℕ × ℕ × ℕ) := x t.1 t.2.1 * y t.1 t.2.2
  have h : ∑ t ∈ factors m n, f t < base := by
    apply no_carry hm hn
    rintro ⟨v,i,j⟩ ht
    simp only [factors,mem_product,mem_range,Nat.lt_succ_iff] at ht
    exact Nat.mul_le_mul (hx v ht.1 i ht.2.1).le (hy v ht.1 j ht.2.2).le
  have d := Packed.digit_sum _ _ (fun t ↦ t.2.1 + t.2.2) m h
  simp only [factors,sum_product,f] at d
  refine (congrArg (Packed.digit base m) ?_).trans (d.trans ?_)
  · refine sum_congr rfl fun v _ ↦ ?_
    rw [poly,poly,sum_mul]
    simp only [mul_sum,pow_add]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  refine sum_congr rfl fun v _ ↦ sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [sum_eq_single_of_mem (m-i) (mem_range.mpr (by omega)),ite_eq_left (by omega)]
  intro j _ ne
  exact ite_eq_right (by omega)

def trim (f : ℕ → Box) (k i : ℕ) : Box := if i < k then f i else ⟨0,0⟩

theorem vector_eq (f : ℕ → Box) {k : ℕ} (hk : k ≤ m+1) (p : Box → ℕ)
    (hp : p = Box.lo ∨ p = Box.hi) :
    p (Grid.vector f k) = poly m (fun i ↦ p (trim f k i)) := by
  have e : p (Grid.vector f k) = ∑ i ∈ range k, p (f i) * base^i := by
    clear hk
    induction k with
    | zero => rcases hp with rfl|rfl <;> simp [Grid.vector]
    | succ k ih =>
      rw [sum_range_succ,← ih]
      rcases hp with rfl|rfl <;> rfl
  rw [e,poly]
  refine Eq.trans ?_ (sum_subset (range_mono hk) ?_)
  · exact sum_congr rfl fun i hi ↦ by rw [trim,ite_eq_left (mem_range.mp hi)]
  intro i _ hi
  rw [mem_range] at hi
  rcases hp with rfl|rfl <;> simp [trim,hi]

theorem atNat_eq {α : Type} (i : ℕ) (f : ℕ → α) : atNat i f = f i := by
  cases i <;> rfl

namespace Grid

variable (g : Grid) (i j : ℕ)

def X (v : ℕ) :=
  let m := (g.row i).key.length
  trim (fun k ↦ (g.get ((g.row i).x k) ((g.col j).x v)).last)
    (if v == 0 then m else m+1)

def Y (v : ℕ) :=
  let p := (g.row i).key
  let m := p.length
  trim (fun k ↦ (g.get ((g.row i).y k) ((g.col j).y v)).total)
    (if width p m == m && v == (g.col j).key.length then m else m+1)

theorem projected (p : Box → ℕ) (hp : p = Box.lo ∨ p = Box.hi) (v : ℕ) :
    p (g.cut i j v) =
      poly (g.row i).key.length (fun k ↦ p (g.X i j v k)) *
      poly (g.row i).key.length (fun k ↦ p (g.Y i j v k)) := by
  simp only [cut,atNat_eq,xs,ys,X,Y]
  have e (x y : Box) : p (x.mul y) = p x * p y := by rcases hp with rfl|rfl <;> rfl
  rw [e,vector_eq (m := (g.row i).key.length) _ (by split <;> omega) _ hp,
    vector_eq (m := (g.row i).key.length) _ (by split <;> omega) _ hp]

theorem collect (p : Box → ℕ) (hp : p = Box.lo ∨ p = Box.hi) (n : ℕ) :
    p (g.combine i j n) = ∑ v ∈ range n,
      poly (g.row i).key.length (fun k ↦ p (g.X i j v k)) *
      poly (g.row i).key.length (fun k ↦ p (g.Y i j v k)) := by
  induction n with
  | zero => rcases hp with rfl|rfl <;> simp [combine]
  | succ n ih =>
    rw [sum_range_succ,← ih,← projected g i j p hp]
    rcases hp with rfl|rfl <;> rfl

def extracted :=
  let s := g.combine i j ((g.col j).key.length+1)
  let m := (g.row i).key.length
  (⟨Packed.digit base m s.lo, Packed.digit base m s.hi⟩ : Box)

theorem extracted_ok (hm : (g.row i).key.length ≤ 18) (hn : (g.col j).key.length ≤ 18)
    (hx : ∀ v ≤ (g.col j).key.length, ∀ k ≤ (g.row i).key.length, Bound (g.X i j v k))
    (hy : ∀ v ≤ (g.col j).key.length, ∀ k ≤ (g.row i).key.length, Bound (g.Y i j v k))
    (p : Box → ℕ) (hp : p = Box.lo ∨ p = Box.hi) :
    p (g.extracted i j) = ∑ v ∈ range ((g.col j).key.length+1),
      ∑ k ∈ range ((g.row i).key.length+1),
        p (g.X i j v k) * p (g.Y i j v ((g.row i).key.length-k)) := by
  have e : p (g.extracted i j) = Packed.digit base (g.row i).key.length
      (p (g.combine i j ((g.col j).key.length+1))) := by rcases hp with rfl|rfl <;> rfl
  rw [e,g.collect i j p hp]
  apply middle hm hn
  · intro v hv k hk
    rcases hp with rfl|rfl
    · exact (hx v hv k hk).1
    exact (hx v hv k hk).2
  intro v hv k hk
  rcases hp with rfl|rfl
  · exact (hy v hv k hk).1
  exact (hy v hv k hk).2

end Grid
end Domino.Checker.Direct.Chart
