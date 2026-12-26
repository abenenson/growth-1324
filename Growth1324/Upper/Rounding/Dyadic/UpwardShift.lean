import Growth1324.Upper.Rounding.Dyadic.SharedWord

/-! Signed upward shifts for the potential and its scaled Token return. -/
namespace Folded.Order.Arithmetic
open Contour Error Packed Finset

def upOK (R : Slice) (t : ℕ) (p : ℤ) : Bool :=
  decide (t < R.stride ∧ R.lane < R.count ∧ R.modes R.lane = .up ∧
    R.fields R.lane = p ∧ R.input = pack R.stride R.count R.fields ∧
    R.biasWord = pack R.stride R.count (fun _ => R.bias) ∧
    (R.offsets : ℤ) = pack R.stride R.count (fun j => delta t (R.modes j)) ∧
    R.mask = low R.stride R.count t ∧
    fitsAll R.stride R.count (fun j => R.fields j + base t * R.bias) = true ∧
    fitsAll R.stride R.count (adjusted t R.bias R.modes R.fields) = true)

variable {R : Slice} {t : ℕ} {p y u : ℤ} {v : ℝ}

theorem upward (ok : upOK R t p = true) : result R t = rd t .up p := by
  unfold upOK at ok
  obtain ⟨ht,hl,hm,rfl,hx,hb,ho,mask,pre,post⟩ := of_decide_eq_true ok
  unfold result
  rw [read_round ht hx hb ho mask (fits_of pre) (fits_of post) hl, hm]
  split
  · subst t
    exact (zero_shift _ _).symm
  rfl

theorem upward_strict (ok : upOK R t p = true) (j : ℕ) (hj : j < R.count) :
    R.fields j + delta t (R.modes j) + base t * R.bias < base R.stride := by
  unfold upOK at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,post⟩ := of_decide_eq_true ok
  exact (fits_of post j hj).2

theorem potential_ceiling (rep : Rep (50+t) p v) (ok : upOK R t p = true) :
    Ceiling v (result R t) := by
  refine ⟨t,p,?_,upward ok⟩
  unfold Rep at rep
  rw [div_eq_iff (pow_ne_zero t (two_ne_zero : (2:ℝ) ≠ 0)), rep, pow_add]
  ring

theorem unique_ceiling (ce : Ceiling v y) : ⌈(2:ℝ)^50*v⌉ = y := by
  obtain ⟨k,z,eq,rfl⟩ := ce
  rw [← eq, Int.ceil_eq_iff]
  have pos : (0:ℝ) < 2^k := pow_pos (by norm_num) _
  rw [lt_div_iff₀ pos, div_le_iff₀ pos, sub_mul, one_mul]
  constructor
  · exact_mod_cast (ceil_spec k z).1
  exact_mod_cast (ceil_spec k z).2

def net (y : ℤ) (R : Slice) := y - 1 - result R 30

theorem net_eq (y : ℤ) (ok : upOK R 30 (scaledToken u) = true) :
    net y R = rawSlack y u := by
  rw [net, upward ok]
  rfl

theorem sign_iff (y u : ℤ) :
    2^18 ≤ rawSlack y u * 2^20 ↔ 1 ≤ rawSlack y u := by
  omega

variable {n : ℕ} (e : Site ≃ Fin n) (B : Book)

/-- Potential coefficients use exponent 10+t. Every feature is from the shared book,
including columns outside a tier's active projection. -/
def numerator (c : Fin 26 → ℤ) (i : Fin n) :=
  biased (literal e (Function.Embedding.refl _) B i) c

noncomputable def potential (t : ℕ) (c : Fin 26 → ℤ) (i : Fin n) :=
  dot (features e (Function.Embedding.refl _) B i) (decode (10+t) c)

theorem potential_rep (t : ℕ) (c : Fin 26 → ℤ) (i : Fin n) :
    Rep (50+t) (numerator e B c i) (potential e B t c i) := by
  rw [show 50+t = 40+(10+t) by omega, numerator, corrected]
  unfold potential dot
  apply totalRep
  intro j
  refine times ?_ (decoded (10+t) (c j))
  unfold Rep
  simp only [features, literal, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  rw [mul_div_cancel₀ _ (pow_ne_zero 40 (two_ne_zero : (2:ℝ) ≠ 0))]

end Folded.Order.Arithmetic
