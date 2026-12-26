module

public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.StoredSeries

/-! # The exact sizes of the centers

A limb below the offset holds a negative center. Its complement minus the offset plus one is the
size of that center. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Finset Filter Topology

/-- One limb. `H` is the offset and `W` the end of the limb. -/
theorem size_limb {H W d : ℕ} {c : ℤ} (hW : W = 2*H) (hd : (d : ℤ) = c+H) (b : |c| < H)
    (flip : d ^^^ (W-1) = W-1-d) :
    H ≤ d ^^^ ((W-1)*(1-d/H)) ∧ (d ^^^ ((W-1)*(1-d/H)))-H+(1-d/H) = c.natAbs := by
  obtain ⟨b₁,b₂⟩ := abs_lt.mp b
  by_cases p : 0 ≤ c
  · have t : d/H = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [t,Nat.sub_self,mul_zero,Nat.xor_zero]
    omega
  have t : d/H = 0 := Nat.div_eq_of_lt (by omega)
  rw [t,Nat.sub_zero,mul_one,flip]
  omega

/-- All limbs at once. `D` holds the shifted centers and `o` a one in every limb. -/
theorem sizes {w v n D o h : ℕ} (hw : w = v+1) {c : ℕ → ℤ} (b : ∀ k < n, |c k| < 2^v)
    (hD : D = dig w n fun k ↦ (c k+2^v).toNat) (ho : o = dig w n fun _ ↦ 1) (hh : h = dig w n fun _ ↦ 2^v) :
    ((D ^^^ ((o-((D >>> v) &&& o))*(2^w-1)))-h)+(o-((D >>> v) &&& o)) = dig w n fun k ↦ (c k).natAbs := by
  have dl : ∀ k < n, (c k+2^v).toNat < 2^w := fun k hk ↦ limb_lt hw (b k hk)
  have top : ∀ k < n, (c k+2^v).toNat/2^v ≤ 1 := fun k hk ↦ by
    have t : (c k+2^v).toNat < 2^v*2 := by
      rw [← pow_succ,← hw]
      exact dl k hk
    have := Nat.div_lt_of_lt_mul t
    omega
  have bit : (D >>> v) &&& o = dig w n fun k ↦ (c k+2^v).toNat/2^v := by
    have t := dig_down (w := w) (b := v) (u := 1) (by omega) one_pos dl
    rw [show 2^1-1 = 1 from rfl] at t
    rw [hD,ho]
    exact t
  have neg : o-((D >>> v) &&& o) = dig w n fun k ↦ 1-(c k+2^v).toNat/2^v := by
    rw [bit,ho,dig_sub top]
  have lim : ∀ k < n, (2^w-1)*(1-(c k+2^v).toNat/2^v) < 2^w := fun k _ ↦ by
    refine (Nat.mul_le_mul_left _ (Nat.sub_le 1 _)).trans_lt ?_
    rw [mul_one]
    exact Nat.sub_lt (Nat.two_pow_pos w) one_pos
  have each : ∀ k < n, 2^v ≤ (c k+2^v).toNat ^^^ ((2^w-1)*(1-(c k+2^v).toNat/2^v)) ∧
      ((c k+2^v).toNat ^^^ ((2^w-1)*(1-(c k+2^v).toNat/2^v)))-2^v+(1-(c k+2^v).toNat/2^v) = (c k).natAbs :=
    fun k hk ↦ by
      refine size_limb (by rw [hw,pow_succ']) ?_ ?_ (flip_limb (dl k hk))
      · rw [Int.toNat_of_nonneg (limb_pos (b k hk)),Nat.cast_pow,Nat.cast_ofNat]
      rw [Nat.cast_pow,Nat.cast_ofNat]
      exact b k hk
  rw [neg,hD,hh,mul_comm,dig_mul,dig_xor (by omega) dl lim,dig_sub fun k hk ↦ (each k hk).1,dig_add]
  exact dig_congr fun k hk ↦ (each k hk).2

section Fields
variable (p : Par) (a : Pk)

theorem tight_x : (a.tight p).x = a.x := by simp only [Pk.tight,Pk.seal]
theorem tight_r : (a.tight p).r = a.r := by simp only [Pk.tight,Pk.seal]
theorem tight_g : (a.tight p).g =
    (((a.x+p.half)%p.N ^^^ ((p.ones-((((a.x+p.half)%p.N) >>> 383) &&& p.ones))*p.neg))-p.half)+
      (p.ones-((((a.x+p.half)%p.N) >>> 383) &&& p.ones)) := rfl
end Fields

theorem Rep.tight {n : ℕ} {a : Pk} {c : ℕ → ℤ} {ρ γ : ℕ → ℕ} (R : Rep n a c ρ γ) :
    Rep n (a.tight (par n)) c ρ fun k ↦ (c k).natAbs := by
  refine ⟨by rw [tight_x]; exact R.x,by rw [tight_x]; exact R.lt,by rw [tight_r]; exact R.r,?_,
    fun k _ ↦ (Int.natCast_natAbs _).ge,fun k hk ↦ ⟨(R.room k hk).1,?_⟩⟩
  · rw [tight_g,par_half,par_N,par_ones,par_neg]
    exact sizes (w := 384) (v := 383) rfl (fun k hk ↦ R.small hk) R.wrap rfl rfl
  have s : (((c k).natAbs : ℕ) : ℤ) ≤ ((γ k : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    exact R.le k hk
  exact (Int.ofNat_le.mp s).trans_lt (R.room k hk).2

/-- The sizes become the exact absolute centers. -/
theorem Rel.tight {n m : ℕ} {s : ℝ} {a : Pk} {f : ℝ → ℝ} (ha : Rel n m s a f) :
    Rel n m s (a.tight (par n)) f := by
  refine ⟨ha.1,fun z ↦ ?_⟩
  obtain ⟨c,ρ,γ,R,q⟩ := ha.2 (seal_flag z).1
  exact ⟨c,ρ,_,R.tight,q⟩

end Domino.Motif.Eight.Arith.Pack
