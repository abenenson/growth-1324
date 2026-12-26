module

public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.StoredSeries

/-! # A packed literal around interval cells -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Finset Filter Topology

theorem dig_limb (n y : ℕ) : dig 384 n (limb y) = y%2^(384*n) := dig_limbs 384 n y

/-- The limbs of the shifted number, minus the offset, are centers of the number itself. -/
theorem center_limbs (w v n x : ℕ) :
    (x : ℤ) ≡ sig w n (fun k ↦ (((x+dig w n fun _ ↦ 2^v)%2^(w*n)/2^(w*k)%2^w : ℕ) : ℤ)-2^v) [ZMOD 2^(w*n)] := by
  have key : (((x+dig w n fun _ ↦ 2^v)%2^(w*n) : ℕ) : ℤ) ≡ x+((dig w n fun _ ↦ 2^v : ℕ) : ℤ) [ZMOD 2^(w*n)] :=
    mod_rep (of_eq_mod (Nat.cast_add _ _))
  have d : (dig w n fun k ↦ (x+dig w n fun _ ↦ 2^v)%2^(w*n)/2^(w*k)%2^w) = (x+dig w n fun _ ↦ 2^v)%2^(w*n) := by
    rw [dig_limbs,Nat.mod_mod]
  generalize (x+dig w n fun _ ↦ 2^v)%2^(w*n) = Z at key d ⊢
  have e : sig w n (fun k ↦ ((Z/2^(w*k)%2^w : ℕ) : ℤ)-2^v) = (Z : ℤ)-((dig w n fun _ ↦ 2^v : ℕ) : ℤ) := by
    rw [← congrArg (Nat.cast : ℕ → ℤ) d,sig_cast,sig_cast,sig_sub]
    exact sig_congr fun k _ ↦ by rw [Nat.cast_pow 2 v,Nat.cast_ofNat]
  rw [e]
  have t := key.sub_right ((dig w n fun _ ↦ 2^v : ℕ) : ℤ)
  rw [add_sub_cancel_right] at t
  exact t.symm

theorem center_sig (n x : ℕ) : (x : ℤ) ≡ sig 384 n (center n x) [ZMOD 2^(384*n)] := by
  have t := center_limbs 384 383 n x
  rw [← const_dig n (2^383)] at t
  exact t

/-- Change of units, from `1/A` to `1/B`. -/
theorem units {lo hi v c r A B : ℝ} (P : 0 < A) (Q : 0 < B) (p : lo ≤ v*A) (q : v*A ≤ hi) (l : (c-r)*A ≤ lo*B)
    (u : hi*B ≤ (c+r)*A) : |v*B-c| ≤ r := by
  have p' := mul_le_mul_of_nonneg_right p Q.le
  have q' := mul_le_mul_of_nonneg_right q Q.le
  refine abs_le.mpr ⟨?_,?_⟩ <;> refine le_of_mul_le_mul_right ?_ P <;> linarith

theorem cell_real {a : Num} {v : ℝ} (h : Holds a v) {c : ℤ} {r : ℕ} (l : (c-r)*10^31 ≤ a.cell.lo*2^112)
    (u : a.cell.hi*2^112 ≤ (c+r)*10^31) : |v*2^112-c| ≤ (r : ℝ) := by
  obtain ⟨p,q⟩ := h.mem
  have e : ((Compact.scale 31 : ℤ) : ℝ) = 10^31 := by
    rw [Compact.scale,Int.cast_pow,Int.cast_ofNat]
  rw [e] at p q
  exact units (pow_pos (by norm_num) _) (pow_pos (by norm_num) _) p q (by exact_mod_cast l) (by exact_mod_cast u)

/-- A checked literal encloses every function that the interval cells enclose. -/
theorem covers_sound {n m : ℕ} (hm : m ≤ n) {s : ℝ} {a : Ser n Num} {P : Pk} {f : ℝ → ℝ} (h : Taylor m s a f)
    (g : covers n m a.co P = true) : Rel n m s P f := by
  refine ⟨h.1,fun _ ↦ ?_⟩
  simp only [covers,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Nat.blt_eq,List.all_eq_true,
    List.mem_range] at g
  obtain ⟨⟨gx,gr,gg⟩,c⟩ := g
  refine ⟨center n P.x,limb P.r,limb P.g,⟨center_sig n P.x,gx,?_,?_,fun k hk ↦ (c k hk).1.1,
    fun k hk ↦ (c k hk).1.2⟩,fun k hk ↦ ?_⟩
  · rw [dig_limb,Nat.mod_eq_of_lt gr]
  · rw [dig_limb,Nat.mod_eq_of_lt gg]
  obtain ⟨l,u⟩ := (c k (hk.trans_le hm)).2.resolve_left (by omega)
  exact cell_real (h.2 k hk) l u

end Domino.Motif.Eight.Arith.Pack
