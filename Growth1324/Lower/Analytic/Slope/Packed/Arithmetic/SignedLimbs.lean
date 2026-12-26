module

public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.Limbs

/-! # Signed limbs in two's complement

All widths are variables. A number is congruent to a signed sum of limbs, and the
offset `2^v` on every limb turns that congruence into an equality of limbs. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Finset

theorem sig_add (w n : ℕ) (c d : ℕ → ℤ) : sig w n c+sig w n d = sig w n fun k ↦ c k+d k := by
  simp only [sig,← sum_add_distrib,add_mul]

theorem sig_sub (w n : ℕ) (c d : ℕ → ℤ) : sig w n c-sig w n d = sig w n fun k ↦ c k-d k := by
  simp only [sig,← sum_sub_distrib,sub_mul]

theorem sig_cast (w n : ℕ) (f : ℕ → ℕ) : ((dig w n f : ℕ) : ℤ) = sig w n fun k ↦ (f k : ℤ) := by
  simp [dig,sig]

theorem sig_congr {w n : ℕ} {c d : ℕ → ℤ} (h : ∀ k < n, c k = d k) : sig w n c = sig w n d :=
  sum_congr rfl fun k hk ↦ by rw [h k (mem_range.mp hk)]

theorem sig_one (w : ℕ) (c : ℕ → ℤ) : sig w 1 c = c 0 := by simp [sig]

theorem sig_first (w n : ℕ) (c : ℕ → ℤ) : sig w (n+1) c = c 0+2^w*sig w n fun k ↦ c (k+1) := by
  rw [sig,sum_range_succ',sig,mul_sum,mul_zero,pow_zero,mul_one,add_comm]
  congr 1
  exact sum_congr rfl fun k _ ↦ by rw [mul_add,mul_one,pow_add]; ring

theorem sig_only (w n : ℕ) (a : ℤ) : (sig w (n+1) fun k ↦ if k = 0 then a else 0) = a := by
  rw [sig_first]
  simp [sig]

/-- Convolution of limbs. -/
def conv (c d : ℕ → ℤ) (k : ℕ) : ℤ := ∑ i ∈ range (k+1), c i*d (k-i)

theorem sig_mul (w n : ℕ) (c d : ℕ → ℤ) : sig w n c*sig w n d ≡ sig w n (conv c d) [ZMOD 2^(w*n)] := by
  have e : sig w n (conv c d) = ∑ i ∈ range n, ∑ j ∈ range (n-i), c i*d j*2^(w*(i+j)) := by
    rw [← sum_range_diag_flip n fun i j ↦ c i*d j*2^(w*(i+j))]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [conv,sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [show i+(k-i) = k by have := mem_range.mp hi; omega]
  rw [e,sig,sig,sum_mul_sum]
  refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)
  rw [← sum_sub_distrib]
  refine dvd_sum fun i hi ↦ ?_
  have hn : n-i ≤ n := Nat.sub_le _ _
  rw [← sum_range_add_sum_Ico _ hn]
  have s : ∑ j ∈ range (n-i), c i*2^(w*i)*(d j*2^(w*j)) = ∑ j ∈ range (n-i), c i*d j*2^(w*(i+j)) :=
    sum_congr rfl fun j _ ↦ by rw [mul_add,pow_add]; ring
  rw [s,add_sub_cancel_left]
  refine dvd_sum fun j hj ↦ ?_
  have l := (mem_Ico.mp hj).1
  have p : (2:ℤ)^(w*n) ∣ 2^(w*(i+j)) := pow_dvd_pow _ (Nat.mul_le_mul_left _ (by omega))
  have q : c i*2^(w*i)*(d j*2^(w*j)) = c i*d j*2^(w*(i+j)) := by rw [mul_add,pow_add]; ring
  rw [q]
  exact Dvd.dvd.mul_left p _

/-! ## Congruences of stored numbers -/

theorem of_eq_mod {a b N : ℤ} (h : a = b) : a ≡ b [ZMOD N] := by
  subst h
  exact Int.ModEq.refl _

/-- Reduction keeps the congruence. -/
theorem mod_rep {w n x : ℕ} {z : ℤ} (h : (x : ℤ) ≡ z [ZMOD 2^(w*n)]) :
    ((x%2^(w*n) : ℕ) : ℤ) ≡ z [ZMOD 2^(w*n)] := by
  push_cast
  exact (Int.mod_modEq _ _).trans h

/-- Adding the complement subtracts. -/
theorem back_rep {w n x y : ℕ} {a b : ℤ} (hx : (x : ℤ) ≡ a [ZMOD 2^(w*n)]) (hy : (y : ℤ) ≡ b [ZMOD 2^(w*n)])
    (le : y ≤ 2^(w*n)) : ((x+(2^(w*n)-y) : ℕ) : ℤ) ≡ a-b [ZMOD 2^(w*n)] := by
  have e : ((x+(2^(w*n)-y) : ℕ) : ℤ) = (x-y)+2^(w*n) := by
    rw [Nat.cast_add,Nat.cast_sub le]
    push_cast
    ring
  rw [e]
  have t : ((x : ℤ)-y)+2^(w*n) ≡ x-y [ZMOD 2^(w*n)] := Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩
  exact t.trans (hx.sub hy)

/-- A shifted center is not negative and stays inside its limb. -/
theorem limb_pos {v : ℕ} {z : ℤ} (b : |z| < 2^v) : 0 ≤ z+2^v := by linarith [(abs_lt.mp b).1]

theorem limb_lt {w v : ℕ} (hw : w = v+1) {z : ℤ} (b : |z| < 2^v) : (z+2^v).toNat < 2^w := by
  have u := (abs_lt.mp b).2
  have e : (2:ℤ)^w = 2^v+2^v := by rw [hw,pow_succ]; ring
  refine (Int.toNat_lt (limb_pos b)).mpr ?_
  rw [Nat.cast_pow,Nat.cast_ofNat]
  linarith

/-- Two's complement plus the offset has the shifted centers as its limbs. -/
theorem wrap {w v n X : ℕ} (hw : w = v+1) {c : ℕ → ℤ} (h : (X : ℤ) ≡ sig w n c [ZMOD 2^(w*n)])
    (b : ∀ k < n, |c k| < 2^v) :
    (X+dig w n fun _ ↦ 2^v)%2^(w*n) = dig w n fun k ↦ (c k+2^v).toNat := by
  have lt : (dig w n fun k ↦ (c k+2^v).toNat) < 2^(w*n) := dig_lt fun k hk ↦ limb_lt hw (b k hk)
  have e : ((dig w n fun k ↦ (c k+2^v).toNat : ℕ) : ℤ) = sig w n c+((dig w n fun _ ↦ 2^v : ℕ) : ℤ) := by
    rw [sig_cast,sig_cast,sig_add]
    exact sig_congr fun k hk ↦ by rw [Int.toNat_of_nonneg (limb_pos (b k hk)),Nat.cast_pow,Nat.cast_ofNat]
  have m : (X+dig w n fun _ ↦ 2^v) ≡ (dig w n fun k ↦ (c k+2^v).toNat) [MOD 2^(w*n)] := by
    rw [← Int.natCast_modEq_iff,e]
    push_cast
    exact Int.ModEq.add_right _ h
  exact Eq.trans m (Nat.mod_eq_of_lt lt)

/-- The same for limbs that are natural numbers. -/
theorem wrapN {w n y : ℕ} {Y : ℕ → ℕ} (h : (y : ℤ) ≡ sig w n (fun k ↦ (Y k : ℤ)) [ZMOD 2^(w*n)])
    (b : ∀ k < n, Y k < 2^w) : y%2^(w*n) = dig w n Y := by
  have m : y ≡ dig w n Y [MOD 2^(w*n)] := by
    rw [← Int.natCast_modEq_iff,sig_cast]
    push_cast
    exact h
  exact Eq.trans m (Nat.mod_eq_of_lt (dig_lt b))

/-- The offset comes off again. -/
theorem offset {w n y u : ℕ} {e : ℕ → ℤ} {Y : ℕ → ℕ} (hy : y = dig w n Y)
    (hY : ∀ k < n, (Y k : ℤ) = e k+2^u) (le : (dig w n fun _ ↦ 2^u) ≤ 2^(w*n)) :
    (((y+(2^(w*n)-dig w n fun _ ↦ 2^u))%2^(w*n) : ℕ) : ℤ) ≡ sig w n e [ZMOD 2^(w*n)] := by
  have a : (y : ℤ) ≡ sig w n (fun k ↦ (Y k : ℤ)) [ZMOD 2^(w*n)] := of_eq_mod (by rw [hy,sig_cast])
  have b : ((dig w n fun _ ↦ 2^u : ℕ) : ℤ) ≡ sig w n (fun _ ↦ ((2^u : ℕ) : ℤ)) [ZMOD 2^(w*n)] :=
    of_eq_mod (sig_cast w n _)
  refine mod_rep ((back_rep a b le).trans ?_)
  rw [sig_sub]
  exact of_eq_mod (sig_congr fun k hk ↦ by rw [hY k hk,Nat.cast_pow,Nat.cast_ofNat,add_sub_cancel_right])

end Domino.Motif.Eight.Arith.Pack
