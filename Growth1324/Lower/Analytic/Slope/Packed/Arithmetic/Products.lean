module

public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.Rounding

/-! # Products of packed series

One product of numbers gives all coefficients. The centers are divided by `2^112`
with an offset that keeps them positive, and two units of radius pay for both roundings. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Finset Filter Topology

/-! ## 1. The stored numbers -/

section Fields
variable (p : Par) (a d : Pk)

theorem down_eq (y : ℕ) : down p y = ((y%p.N) >>> 112) &&& p.mask := rfl
theorem mul_x : (a.mul p d).x = (down p (a.x*d.x+p.half)+p.back)%p.N := rfl
theorem mul_r : (a.mul p d).r = down p (a.g*d.r+a.r*(d.g+d.r))+p.two := rfl
theorem mul_g : (a.mul p d).g = down p (a.g*d.g)+p.two := rfl
end Fields

theorem down_dig {n y : ℕ} {Y : ℕ → ℕ} (h : y%2^(384*n) = dig 384 n Y) (b : ∀ k < n, Y k < 2^384) :
    down (par n) y = dig 384 n fun k ↦ Y k/2^112 := by
  rw [down_eq,par_N,par_mask,h]
  exact dig_down (by norm_num) (by norm_num) b

/-! ## 2. Bounds -/

section Bounds
variable {n : ℕ} {γ γ' ρ ρ' : ℕ → ℕ}

theorem size_bound (hn : n ≤ 1000) (h : ∀ k < n, γ k < 2^186) (h' : ∀ k < n, γ' k < 2^186) {k : ℕ} (hk : k < n) :
    convN γ γ' k < 2^383 :=
  (convN_pow (r := 10) (v := 382) (hn.trans (by norm_num)) (by norm_num) (fun i hi ↦ (h i hi).le)
    (fun i hi ↦ (h' i hi).le) hk).trans_lt (power_lt (by norm_num))

theorem radius_bound (hn : n ≤ 1000) (h : ∀ k < n, ρ k < 2^186 ∧ γ k < 2^186)
    (h' : ∀ k < n, ρ' k < 2^186 ∧ γ' k < 2^186) {k : ℕ} (hk : k < n) :
    convN γ ρ' k+convN ρ (fun i ↦ γ' i+ρ' i) k < 2^384 := by
  have s : ∀ i < n, γ' i+ρ' i ≤ 2^187 := fun i hi ↦ by
    have := h' i hi
    rw [show (187:ℕ) = 186+1 from rfl,pow_succ]
    omega
  have a := size_bound hn (fun i hi ↦ (h i hi).2) (fun i hi ↦ (h' i hi).1) hk
  have b : convN ρ (fun i ↦ γ' i+ρ' i) k ≤ 2^383 :=
    convN_pow (r := 10) (a := 186) (b := 187) (hn.trans (by norm_num)) (by norm_num) (fun i hi ↦ (h i hi).1.le) s hk
  calc _ < 2^383+2^383 := add_lt_add_of_lt_of_le a b
    _ = 2^384 := by rw [← mul_two,← pow_succ]
end Bounds

/-! ## 3. The product -/

theorem Rep.mul {n : ℕ} {a d : Pk} {c c' : ℕ → ℤ} {ρ ρ' γ γ' : ℕ → ℕ} (hn : n ≤ 1000) (R : Rep n a c ρ γ)
    (R' : Rep n d c' ρ' γ') (z : (a.mul (par n) d).b = 0) :
    Rep n (a.mul (par n) d) (fun k ↦ conv c c' k/2^112)
      (fun k ↦ (convN γ ρ' k+convN ρ (fun i ↦ γ' i+ρ' i) k)/2^112+2) (fun k ↦ convN γ γ' k/2^112+2) := by
  have g₀ : ∀ k < n, convN γ γ' k < 2^383 := fun k hk ↦
    size_bound hn (fun i hi ↦ (R.room i hi).2) (fun i hi ↦ (R'.room i hi).2) hk
  have g₁ : ∀ k < n, convN γ γ' k < 2^384 := fun k hk ↦ pow_up (g₀ k hk) (by norm_num)
  have r₀ : ∀ k < n, convN γ ρ' k+convN ρ (fun i ↦ γ' i+ρ' i) k < 2^384 := fun k hk ↦
    radius_bound hn R.room R'.room hk
  have small : ∀ k < n, |conv c c' k| ≤ convN γ γ' k := fun k hk ↦ conv_abs R.le R'.le hk
  have cb : ∀ k < n, |conv c c' k| < 2^383 := fun k hk ↦ by
    have t : ((convN γ γ' k : ℕ) : ℤ) < ((2^383 : ℕ) : ℤ) := Int.ofNat_lt.mpr (g₀ k hk)
    rw [Nat.cast_pow,Nat.cast_ofNat] at t
    exact (small k hk).trans_lt t
  -- the centers
  have X₀ : ((a.x*d.x : ℕ) : ℤ) ≡ sig 384 n (conv c c') [ZMOD 2^(384*n)] := by
    rw [Nat.cast_mul]
    exact (R.x.mul R'.x).trans (sig_mul 384 n c c')
  have X := Pack.wrap (w := 384) (v := 383) rfl X₀ cb
  have Xb : ∀ k < n, (conv c c' k+2^383).toNat < 2^384 := fun k hk ↦
    limb_lt (w := 384) (v := 383) rfl (cb k hk)
  -- radii and sizes
  have Yr : (a.g*d.r+a.r*(d.g+d.r))%2^(384*n) =
      dig 384 n fun k ↦ convN γ ρ' k+convN ρ (fun i ↦ γ' i+ρ' i) k := by
    refine wrapN ?_ r₀
    rw [R.g,R'.r,R.r,R'.g,dig_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,sig_cast,sig_cast,sig_cast,sig_cast]
    refine ((sig_mul 384 n _ _).add (sig_mul 384 n _ _)).trans (of_eq_mod ?_)
    rw [sig_add]
    exact sig_congr fun k _ ↦ by rw [Nat.cast_add,convN_cast,convN_cast]
  have Yg : (a.g*d.g)%2^(384*n) = dig 384 n fun k ↦ convN γ γ' k := by
    refine wrapN ?_ g₁
    rw [R.g,R'.g,Nat.cast_mul,sig_cast,sig_cast]
    refine (sig_mul 384 n _ _).trans (of_eq_mod ?_)
    exact sig_congr fun k _ ↦ by rw [convN_cast]
  have hr : (a.mul (par n) d).r =
      dig 384 n fun k ↦ (convN γ ρ' k+convN ρ (fun i ↦ γ' i+ρ' i) k)/2^112+2 := by
    rw [mul_r,down_dig Yr r₀,par_two,dig_add]
  have hg : (a.mul (par n) d).g = dig 384 n fun k ↦ convN γ γ' k/2^112+2 := by
    rw [mul_g,down_dig Yg g₁,par_two,dig_add]
  refine ⟨?_,?_,hr,hg,fun k hk ↦ size_div 112 (small k hk),?_⟩
  · rw [mul_x,par_half,par_back,par_N]
    exact offset (down_dig X Xb) (fun k hk ↦ shift_div (by norm_num) (limb_pos (cb k hk))) (const_le (power_lt (by norm_num)))
  · rw [mul_x,par_N]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  exact flag_room hr hg (fun k hk ↦ ⟨limb_div (by norm_num) (by norm_num) (r₀ k hk),
    limb_div (by norm_num) (by norm_num) (g₁ k hk)⟩) z

theorem Rel.mul {n m : ℕ} {s : ℝ} {a d : Pk} {f g : ℝ → ℝ} (hn : n ≤ 1000) (hm : m ≤ n)
    (ha : Rel n m s a f) (hd : Rel n m s d g) : Rel n m s (a.mul (par n) d) (f*g) := by
  refine ⟨ha.1.mul hd.1,fun z ↦ ?_⟩
  obtain ⟨z₁,z₂⟩ := Nat.or_eq_zero_iff.mp (seal_flag z).1
  obtain ⟨c,ρ,γ,R,e⟩ := ha.2 z₁
  obtain ⟨c',ρ',γ',R',e'⟩ := hd.2 z₂
  refine ⟨_,_,_,R.mul hn R' z,fun k hk ↦ ?_⟩
  have E := conv_error (F := tay f s) (G := tay g s) (S := 2^112) (k := k) (fun i hi ↦ e i (hi.trans_lt hk))
    (fun i hi ↦ e' i (hi.trans_lt hk)) (fun i hi ↦ R.le i ((hi.trans_lt hk).trans_le hm))
    (fun i hi ↦ R'.le i ((hi.trans_lt hk).trans_le hm))
  rw [← upTo_real,← tay_mul ha.1 hd.1] at E
  exact round_error 112 E

end Domino.Motif.Eight.Arith.Pack
