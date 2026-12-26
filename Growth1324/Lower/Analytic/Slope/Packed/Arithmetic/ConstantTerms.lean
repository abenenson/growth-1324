module

public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.StoredSeries

/-! # The constant coefficient, constants of any length, and one place down -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Finset Filter Topology

section Fields
variable (p : Par) (a : Pk)

theorem head_x : a.head.x = a.x%2^384 := rfl
theorem head_r : a.head.r = a.r%2^384 := rfl
theorem head_g : a.head.g = a.g%2^384 := rfl
theorem lift_x : (a.lift p).x = a.x+(a.x >>> 383)*p.ext := rfl
theorem shift_x : (a.shift p).x = ((((a.x+p.half)%p.N) >>> 384)+p.top)%p.N := rfl
theorem shift_r : (a.shift p).r = a.r >>> 384 := rfl
theorem shift_g : (a.shift p).g = a.g >>> 384 := rfl

/-! Here `rfl` would compare the two series first and unroll the shift by 383 places. -/

theorem lift_r : (a.lift p).r = a.r := by simp only [Pk.lift]
theorem lift_g : (a.lift p).g = a.g := by simp only [Pk.lift]
theorem head_b : a.head.b = a.b := by simp only [Pk.head]
theorem lift_b : (a.lift p).b = a.b := by simp only [Pk.lift]
theorem shift_b : (a.shift p).b = a.b := by simp only [Pk.shift]
end Fields

/-! ## 1. The constant coefficient -/

theorem mod_end (x w : ℕ) : x%2^w < 2^w := Nat.mod_lt _ (Nat.two_pow_pos w)

theorem low_sig {w l X : ℕ} {c : ℕ → ℤ} (h : (X : ℤ) ≡ sig w (l+1) c [ZMOD 2^(w*(l+1))]) :
    ((X%2^w : ℕ) : ℤ) ≡ c 0 [ZMOD 2^w] := by
  have d : (2:ℤ)^w ∣ 2^(w*(l+1)) := pow_dvd_pow _ (Nat.le_mul_of_pos_right w l.succ_pos)
  rw [Int.natCast_mod,Nat.cast_pow,Nat.cast_ofNat]
  refine (Int.mod_modEq _ _).trans ((Int.ModEq.of_dvd d h).trans ?_)
  rw [sig_first]
  exact Int.modEq_iff_dvd.mpr ⟨-(sig w l fun k ↦ c (k+1)),by ring⟩

theorem Rep.head {l : ℕ} {a : Pk} {c : ℕ → ℤ} {ρ γ : ℕ → ℕ} (R : Rep (l+1) a c ρ γ) : Rep 1 a.head c ρ γ := by
  have r := R.room 0 l.succ_pos
  refine ⟨?_,?_,?_,?_,fun k hk ↦ R.le k (by omega),fun k hk ↦ R.room k (by omega)⟩
  · rw [head_x,mul_one,sig_one]
    exact low_sig R.x
  · rw [head_x,mul_one]
    exact mod_end a.x 384
  · rw [head_r,R.r,dig_low (room_up r.1),dig_one]
  rw [head_g,R.g,dig_low (room_up r.2),dig_one]

/-- The constant coefficient as a constant series of length one. -/
theorem Rel.head {n m : ℕ} {s : ℝ} {a : Pk} {f : ℝ → ℝ} (hm : 0 < m) (le : m ≤ n) (ha : Rel n m s a f)
    (u : ℝ) : Rel 1 1 u a.head (fun _ ↦ f s) := by
  refine ⟨analyticAt_const,fun z ↦ ?_⟩
  obtain ⟨c,ρ,γ,R,e⟩ := ha.2 ((head_b a).symm.trans z)
  obtain ⟨l,rfl⟩ : ∃ l, n = l+1 := ⟨n-1,by omega⟩
  refine ⟨c,ρ,γ,R.head,fun k hk ↦ ?_⟩
  obtain rfl : k = 0 := by omega
  have q := e 0 hm
  rw [tay_zero] at q ⊢
  exact q

/-! ## 2. A constant of any length -/

/-- Sign extension. The top bit of a limb tells whether the center is negative. -/
theorem extend {w v l X : ℕ} (hw : w = v+1) {c : ℤ} (hX : X < 2^w) (e : (X : ℤ) ≡ c [ZMOD 2^w])
    (b : |c| < 2^v) : X+(X >>> v)*(2^(w*(l+1))-2^w) < 2^(w*(l+1)) ∧
      ((X+(X >>> v)*(2^(w*(l+1))-2^w) : ℕ) : ℤ) ≡ c [ZMOD 2^(w*(l+1))] := by
  have big : 2^w ≤ 2^(w*(l+1)) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right w l.succ_pos)
  have W : (2:ℤ)^w = 2*2^v := by rw [hw,pow_succ']
  have P : (0:ℤ) < 2^v := pow_pos (by norm_num) v
  have X₁ : (X : ℤ) < 2^w := by exact_mod_cast hX
  have X₀ : (0:ℤ) ≤ X := Int.natCast_nonneg X
  obtain ⟨c₁,c₂⟩ := abs_lt.mp b
  obtain ⟨t,ht⟩ := e.symm.dvd
  have t₁ : -1 < t := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h (W ▸ (mul_pos two_pos P).le : (0:ℤ) ≤ 2^w)
    linarith
  have t₂ : t < 2 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h (W ▸ (mul_pos two_pos P).le : (0:ℤ) ≤ 2^w)
    linarith
  rw [Nat.shiftRight_eq_div_pow]
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · have E : (X : ℤ) = c := by linarith
    have q : X/2^v = 0 := Nat.div_eq_of_lt (by exact_mod_cast E ▸ c₂)
    rw [q,zero_mul,add_zero]
    exact ⟨hX.trans_le big,of_eq_mod E⟩
  have E : (X : ℤ) = c+2^w := by linarith
  have q : X/2^v = 1 := by
    refine Nat.div_eq_of_lt_le ?_ ?_
    · have : (2:ℤ)^v ≤ X := by linarith
      rw [one_mul]
      exact_mod_cast this
    have : (X : ℤ) < (1+1)*2^v := by linarith
    exact_mod_cast this
  rw [q,one_mul]
  constructor
  · omega
  refine Int.modEq_iff_dvd.mpr ⟨-1,?_⟩
  rw [Nat.cast_add,Nat.cast_sub big,E,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem Rep.lift {l : ℕ} {a : Pk} {c : ℕ → ℤ} {ρ γ : ℕ → ℕ} (R : Rep 1 a c ρ γ) :
    Rep (l+1) (a.lift (par (l+1))) (fun k ↦ if k = 0 then c 0 else 0) (fun k ↦ if k = 0 then ρ 0 else 0)
      (fun k ↦ if k = 0 then γ 0 else 0) := by
  have lt := R.lt
  have x := R.x
  rw [mul_one] at lt x
  rw [sig_one] at x
  obtain ⟨u,v⟩ := extend (l := l) (w := 384) (v := 383) rfl lt x (R.small one_pos)
  refine ⟨?_,?_,?_,?_,fun k _ ↦ ?_,fun k _ ↦ ?_⟩
  · rw [lift_x,par_ext,sig_only]
    exact v
  · rw [lift_x,par_ext]
    exact u
  · rw [dig_only,lift_r,R.r,dig_one]
  · rw [dig_only,lift_g,R.g,dig_one]
  · by_cases h : k = 0
    · simpa [h] using R.le 0 one_pos
    simp [h]
  by_cases h : k = 0
  · simpa only [h,ite_true] using R.room 0 one_pos
  simp only [h,ite_false]
  exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _⟩

/-- A constant at any site and any positive packed length. -/
theorem Rel.lift {n m : ℕ} {u s v : ℝ} {a : Pk} (hn : 0 < n) (ha : Rel 1 1 u a (fun _ ↦ v)) :
    Rel n m s (a.lift (par n)) (fun _ ↦ v) := by
  refine ⟨analyticAt_const,fun z ↦ ?_⟩
  obtain ⟨c,ρ,γ,R,e⟩ := ha.2 ((lift_b (par n) a).symm.trans z)
  obtain ⟨l,rfl⟩ : ∃ l, n = l+1 := ⟨n-1,by omega⟩
  refine ⟨_,_,_,R.lift,fun k _ ↦ ?_⟩
  have q := e 0 one_pos
  rw [tay_zero] at q
  cases k with
  | zero => simpa only [tay_zero,ite_true] using q
  | succ k => simp [tay_const]

end Domino.Motif.Eight.Arith.Pack
