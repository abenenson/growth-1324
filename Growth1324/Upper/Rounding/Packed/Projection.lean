import Growth1324.Upper.Rounding.Packed.Square
import Growth1324.Upper.Rounding.Packed.PackedToken

namespace Packed

/-- Logical projection for clients. The kernels do not call it. -/
def valueAt (s i : Nat) (b : Int) (p : Nat) : Int :=
  (((p >>> (s*i)) % 2^s : Nat) : Int) - b

variable {a n s w r up close q z offsets mask i : Nat}
  {b : Int} {x y : Vec} {m : Nat → Mode}

theorem read (h : Encodes s n b x up) (v : Fits s n (fun j => x j + b)) (hi : i < n) :
    valueAt s i b up = x i := by
  unfold Encodes at h
  rw [valueAt, Nat.shiftRight_eq_div_pow, Int.natCast_emod, Int.natCast_ediv, h]
  change pack s n (fun j => x j + b) / base (s*i) % base s - b = _
  rw [digit_at hi v, Int.add_sub_cancel]

theorem output_fits {t : Nat} (h : Fits s n (adjusted t b m x)) :
    Fits s n (fun j => rd t (m j) (x j) + b) := by
  intro j hj
  have hh := h j hj
  dsimp only [adjusted] at hh
  dsimp only [rd]
  rw [← Int.add_mul_ediv_left _ _ (Int.ne_of_gt (base_pos t))]
  refine ⟨(Int.ediv_nonneg_iff_of_pos (base_pos t)).mpr hh.1,
    (Int.ediv_lt_iff_lt_mul (base_pos t)).mpr (Int.lt_of_lt_of_le hh.2 ?_)⟩
  have k := Int.mul_le_mul_of_nonneg_left (show 1 ≤ base t by have := base_pos t; omega)
    (Int.le_of_lt (base_pos s))
  simpa using k
/-- With shift below stride and both range checks, reading a field after packed rounding gives its individually rounded value under the specified encodings. -/
theorem round_read {t : Nat} {input bias : Int} (ht : t < s)
    (hx : input = pack s n x) (hb : bias = pack s n (fun _ => b))
    (ho : (offsets : Int) = pack s n (fun j => delta t (m j)))
    (hl : mask = low s n t) (h : Fits s n (fun j => x j + base t * b))
    (hadj : Fits s n (adjusted t b m x)) (hi : i < n) :
    valueAt s i b (roundInt t input bias offsets mask) = rd t (m i) (x i) := by
  exact read (biased ht hx hb ho hl h hadj) (output_fits hadj) hi

theorem token_fits (hq : q < Q)
    (vx : Fits a (w*r+w) (fun j => x j + b)) (vy : Fits a (w*r) (fun j => y j + b))
    (vb : 0 ≤ b ∧ b < base a) :
    Fits a (w*r+w) (fun j => next w r q m x y j + b) := by
  apply step_fits (x := rise w r x) (y := fall w y) hq
  · intro j hj
    dsimp only [rise]
    split
    · exact vx _ (by omega)
    · exact vx _ hj
  · intro j hj
    dsimp only [fall]
    split
    · simpa using vb
    · exact vy _ (by omega)
/-- Under the encoding, range and rounding hypotheses, an in-range token field reads back as the rounded mixture of the shifted inputs. -/
theorem token_read (ha : 0 < a) (hq : q < Q)
    (hx : Encodes (30+a) (w*r+w) b x up)
    (hy : Encodes (30+a) (w*r) b y close)
    (hz : Encodes (30+a) w b (fun _ => 0) z)
    (vx : Fits a (w*r+w) (fun j => x j + b)) (vy : Fits a (w*r) (fun j => y j + b))
    (vb : 0 ≤ b ∧ b < base a)
    (ho : (offsets : Int) = pack (30+a) (w*r+w) (fun j => delta 30 (m j)))
    (hl : mask = low (30+a) (w*r+w) 30) (hi : i < w*r+w) :
    valueAt (30+a) i b (token ((30+a)*w) r q up close z offsets mask) =
      rd 30 (m i) (mix q (rise w r x i) (fall w y i)) := by
  exact read (x := next w r q m x y) (token_ok ha hq hx hy hz vx vy vb ho hl)
    (widen (token_fits hq vx vy vb)) hi

theorem slot {j l : Nat} (hj : j ≤ r) (hl : l < w) :
    rise w r x (w*j+l) = x (w*min (j+1) r+l) ∧
    fall w y (w*j+l) = (if j = 0 then 0 else y (w*(j-1)+l)) := by
  constructor
  · by_cases e : j < r
    · have k := Nat.mul_le_mul_left w e
      rw [Nat.mul_succ] at k
      rw [rise,ite_eq_left (by omega), Nat.min_eq_left e, Nat.mul_succ]
      exact congrArg x (by omega)
    · have k : j = r := by omega
      subst j
      rw [last_open, Nat.min_eq_right (by omega)]
  · cases j with
    | zero => simp [fall,hl]
    | succ j =>
      rw [fall, Nat.mul_succ,ite_eq_right (by omega),ite_eq_right (by omega)]
      exact congrArg y (by rw [Nat.add_sub_cancel]; omega)

theorem copy_step (hq : q < Q) (v : Int) (mode : Mode) :
    rd 30 mode (mix q v v) = v := by
  unfold mix
  rw [← Int.add_mul,weights hq,exact_multiple]

end Packed
