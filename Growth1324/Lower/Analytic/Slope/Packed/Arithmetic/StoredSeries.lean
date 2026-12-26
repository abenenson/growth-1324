module

public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.Masks
public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.SignedLimbs

/-! # The constants of a length and the stored form of a series

Section 1 rewrites each constant of `par n` as limbs. After it no proof unfolds
`par`, so the powers `2^383` and `2^384` stay closed terms that nothing evaluates. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Finset Filter Topology

/-! ## 1. Constants -/

theorem ones_dig (n : ℕ) : onesOf n = dig 384 n fun _ ↦ 1 := ones_limbs (by norm_num) n

theorem const_dig (n a : ℕ) : a*onesOf n = dig 384 n fun _ ↦ a := by
  rw [ones_dig,dig_mul]
  simp only [mul_one]

theorem par_N (n : ℕ) : (par n).N = 2^(384*n) := rfl
theorem par_ones (n : ℕ) : (par n).ones = dig 384 n fun _ ↦ 1 := ones_dig n
theorem par_two (n : ℕ) : (par n).two = dig 384 n fun _ ↦ 2 := const_dig n 2
theorem par_half (n : ℕ) : (par n).half = dig 384 n fun _ ↦ 2^383 := const_dig n (2^383)
theorem par_back (n : ℕ) : (par n).back = 2^(384*n)-dig 384 n fun _ ↦ 2^271 := by
  rw [← const_dig n (2^271)]
  rfl
theorem par_mask (n : ℕ) : (par n).mask = dig 384 n fun _ ↦ 2^272-1 := const_dig n (2^272-1)
theorem par_high (n : ℕ) : (par n).high = dig 384 n fun _ ↦ 2^384-2^186 := const_dig n (2^384-2^186)
theorem par_top (l : ℕ) : (par (l+1)).top = 2^(384*l)*2^383+(2^(384*(l+1))-dig 384 (l+1) fun _ ↦ 2^383) := by
  rw [← const_dig (l+1) (2^383)]
  rfl
theorem par_ext (n : ℕ) : (par n).ext = 2^(384*n)-2^384 := rfl
theorem par_neg (n : ℕ) : (par n).neg = 2^384-1 := rfl

/-! ## 2. Bounds between powers -/

theorem pow_up {x a b : ℕ} (h : x < 2^a) (le : a ≤ b) : x < 2^b :=
  h.trans_le (Nat.pow_le_pow_right (by norm_num) le)

/-- A limb with room is far below the end of its limb. -/
theorem room_up {x : ℕ} (h : x < 2^186) : x < 2^384 := pow_up h (by norm_num)

theorem room_sum {x y : ℕ} (h : x < 2^186) (h' : y < 2^186) : x+y < 2^384 := by
  have t : x+y < 2^187 := by
    rw [show (187:ℕ) = 186+1 from rfl,pow_succ]
    omega
  exact pow_up t (by norm_num)

/-- A constant below the end of a limb gives a number below the end of the series. -/
theorem const_le {w n a : ℕ} (h : a < 2^w) : (dig w n fun _ ↦ a) ≤ 2^(w*n) := (dig_lt fun _ _ ↦ h).le

theorem power_lt {a b : ℕ} (h : a < b) : 2^a < 2^b := Nat.pow_lt_pow_right (by norm_num) h

/-! ## 3. The flag and the room -/

theorem seal_flag {p : Par} {x r g b : ℕ} (z : (Pk.seal p x r g b).b = 0) :
    b = 0 ∧ (g ||| r) &&& p.high = 0 := Nat.or_eq_zero_iff.mp z

/-- While the flag is zero, every radius and every size had room. -/
theorem flag_room {n x r g b : ℕ} {ρ γ : ℕ → ℕ} (hr : r = dig 384 n ρ) (hg : g = dig 384 n γ)
    (lim : ∀ k < n, ρ k < 2^384 ∧ γ k < 2^384) (z : (Pk.seal (par n) x r g b).b = 0) :
    ∀ k < n, ρ k < 2^186 ∧ γ k < 2^186 := by
  have t := (seal_flag z).2
  rw [hr,hg,par_high] at t
  exact dig_room (by norm_num) (by norm_num) (fun k hk ↦ (lim k hk).1) (fun k hk ↦ (lim k hk).2) t

/-- The size of a center is far below the sign bit. -/
theorem Rep.small {n : ℕ} {a : Pk} {c : ℕ → ℤ} {ρ γ : ℕ → ℕ} (R : Rep n a c ρ γ) {k : ℕ} (hk : k < n) :
    |c k| < 2^383 := by
  have t : ((γ k : ℕ) : ℤ) < ((2^383 : ℕ) : ℤ) := Int.ofNat_lt.mpr (pow_up (R.room k hk).2 (by norm_num))
  rw [Nat.cast_pow,Nat.cast_ofNat] at t
  exact (R.le k hk).trans_lt t

/-- The stored number plus the offset has the shifted centers as its limbs. -/
theorem Rep.wrap {n : ℕ} {a : Pk} {c : ℕ → ℤ} {ρ γ : ℕ → ℕ} (R : Rep n a c ρ γ) :
    (a.x+dig 384 n fun _ ↦ 2^383)%2^(384*n) = dig 384 n fun k ↦ (c k+2^383).toNat :=
  Pack.wrap (v := 383) rfl R.x fun _ hk ↦ R.small hk

/-! ## 4. The relation -/

theorem Rel.weaken {n m l : ℕ} {s : ℝ} {a : Pk} {f : ℝ → ℝ} (h : Rel n m s a f) (le : l ≤ m) :
    Rel n l s a f :=
  ⟨h.1,fun z ↦ by
    obtain ⟨c,ρ,γ,R,e⟩ := h.2 z
    exact ⟨c,ρ,γ,R,fun k hk ↦ e k (hk.trans_le le)⟩⟩

theorem Rel.congr {n m : ℕ} {s : ℝ} {a : Pk} {f g : ℝ → ℝ} (h : Rel n m s a f) (e : f =ᶠ[𝓝 s] g) :
    Rel n m s a g :=
  ⟨h.1.congr e,fun z ↦ by
    obtain ⟨c,ρ,γ,R,q⟩ := h.2 z
    exact ⟨c,ρ,γ,R,fun k hk ↦ tay_congr e k ▸ q k hk⟩⟩

end Domino.Motif.Eight.Arith.Pack
