import Growth1324.Upper.Rounding.Dyadic.UpwardShift

/-! Reflected signed blocks. The upper suffix may contain unrelated fields. -/
namespace Folded.Order.Arithmetic
open Error Packed Finset

structure Square where
  tags : List ℕ
  fields : Packed.Vec
  high : ℤ
  input : ℤ
  offsets : ℕ

def reflected (m : ℕ) := List.range m ++ (List.range m).reverse

def squareRoom (s m w : ℕ) : Bool :=
  decide (0 < m ∧ 0 < s ∧ 2*m * 2^(2*w) < 2^(s-1))

variable {m s w : ℕ} {L : Type} (idx : Fin m ≃ L) (X : L → ℤ) (C : Square)

/-- The tag list must match the reflected indices, even where lane values coincide.
Check the actual signed word separately, so correct tags cannot hide bad arithmetic. -/
def layoutOK (s w : ℕ) : Bool :=
  decide (squareRoom s m w = true ∧ C.tags = reflected m ∧
    (∀ i : Fin m, C.fields i.val = X (idx i) ∧ (C.fields i.val).natAbs < 2^w) ∧
    C.input = pack s (2*m) (mirror m C.fields) + base (s*(2*m)) * C.high ∧
    (C.offsets : ℤ) = pack s (2*m+2*m-1) (fun _ => base (s-1)))

def compareSquare (s m : ℕ) (sl : ℤ) : Bool :=
  decide (1 ≤ sl ∧ squareRead s m C.input C.offsets ≤ 2 * (sl * 2^20 - 2^18)^2)

def squareOK (s w : ℕ) (sl : ℤ) : Bool :=
  layoutOK idx X C s w && compareSquare C s m sl

variable [Fintype L]

theorem center (ok : layoutOK idx X C s w = true) :
    squareRead s m C.input C.offsets = 2 * ∑ k, X k ^ 2 := by
  unfold layoutOK at ok
  obtain ⟨room,_,hx,hin,hoff⟩ := of_decide_eq_true ok
  unfold squareRoom at room
  obtain ⟨hm,hs,hc⟩ := of_decide_eq_true room
  have cap : ∀ i, i < m → (C.fields i).natAbs < 2^w :=
    fun i hi => (hx ⟨i,hi⟩).2
  rw [extract hm hs cap hc hin hoff, squares_sum, ← Fin.sum_univ_eq_sum_range]
  have he : (∑ i : Fin m, C.fields i.val ^ 2) = ∑ k, X k ^ 2 := by
    simp only [fun i => (hx i).1]
    exact idx.sum_comp (fun k => X k ^ 2)
  rw [he]

theorem square_iff (sl : ℤ) :
    squareOK idx X C s w sl = true ↔ layoutOK idx X C s w = true ∧ Test X sl := by
  rw [squareOK, Bool.and_eq_true, compareSquare, decide_eq_true_eq]
  refine and_congr_right ?_
  intro h
  rw [center idx X C h, Test]
  omega

theorem quarter {sl : ℤ} (ok : squareOK idx X C s w sl = true) :
    1 ≤ sl ∧ length (fun k => Error.decode (X k)) + allowance ≤ units sl := by
  have ht := ((square_iff idx X C sl).mp ok).2
  obtain ⟨hs,he⟩ := internal X sl ht
  exact ⟨by have := ht.1; omega, le_sub_iff_add_le.mp
    (Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hs,he⟩)⟩

/-- The bound is on the length of the original real vector. -/
theorem norm_bound {sl : ℤ} (ok : squareOK idx X C s w sl = true)
    (hm : Fintype.card L ≤ 174) (x : Folded.Vec L)
    (tick : ∀ k, err (x k) (X k) ≤ 3) :
    length x ≤ units sl := by
  obtain ⟨hs,he⟩ := internal X sl ((square_iff idx X C sl).mp ok).2
  exact transfer x (fun k => Error.decode (X k)) allowance _ _ (by norm_num [allowance]) hs le_rfl
    (full_error hm x X tick) he

end Folded.Order.Arithmetic
