module

public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.StoredSeries

/-! # Sums and differences of packed series -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Finset Filter Topology

/-! ## 1. Real numbers -/

theorem close_add {x y S c d r t : ℝ} (h : |x*S-c| ≤ r) (h' : |y*S-d| ≤ t) : |(x+y)*S-(c+d)| ≤ r+t := by
  obtain ⟨a,b⟩ := abs_le.mp h
  obtain ⟨a',b'⟩ := abs_le.mp h'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem close_sub {x y S c d r t : ℝ} (h : |x*S-c| ≤ r) (h' : |y*S-d| ≤ t) : |(x-y)*S-(c-d)| ≤ r+t := by
  obtain ⟨a,b⟩ := abs_le.mp h
  obtain ⟨a',b'⟩ := abs_le.mp h'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem size_add {c d : ℤ} {x y : ℕ} (h : |c| ≤ x) (h' : |d| ≤ y) : |c+d| ≤ ((x+y : ℕ) : ℤ) := by
  obtain ⟨a,b⟩ := abs_le.mp h
  obtain ⟨a',b'⟩ := abs_le.mp h'
  rw [Nat.cast_add]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem size_sub {c d : ℤ} {x y : ℕ} (h : |c| ≤ x) (h' : |d| ≤ y) : |c-d| ≤ ((x+y : ℕ) : ℤ) := by
  obtain ⟨a,b⟩ := abs_le.mp h
  obtain ⟨a',b'⟩ := abs_le.mp h'
  rw [Nat.cast_add]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-! ## 2. The stored numbers. For a variable `p` these hold by definition. -/

section Fields
variable (p : Par) (a d : Pk)

theorem add_x : (a.add p d).x = (a.x+d.x)%p.N := rfl
theorem add_r : (a.add p d).r = a.r+d.r := rfl
theorem add_g : (a.add p d).g = a.g+d.g := rfl
theorem sub_x : (a.sub p d).x = (a.x+(p.N-d.x))%p.N := rfl
theorem sub_r : (a.sub p d).r = a.r+d.r := rfl
theorem sub_g : (a.sub p d).g = a.g+d.g := rfl
end Fields

section Stored
variable {n : ℕ} {a d : Pk} {c c' : ℕ → ℤ} {ρ ρ' γ γ' : ℕ → ℕ}

theorem Rep.add (R : Rep n a c ρ γ) (R' : Rep n d c' ρ' γ') (z : (a.add (par n) d).b = 0) :
    Rep n (a.add (par n) d) (fun k ↦ c k+c' k) (fun k ↦ ρ k+ρ' k) (fun k ↦ γ k+γ' k) := by
  have hr : (a.add (par n) d).r = dig 384 n fun k ↦ ρ k+ρ' k := by rw [add_r,R.r,R'.r,dig_add]
  have hg : (a.add (par n) d).g = dig 384 n fun k ↦ γ k+γ' k := by rw [add_g,R.g,R'.g,dig_add]
  refine ⟨?_,?_,hr,hg,fun k hk ↦ size_add (R.le k hk) (R'.le k hk),?_⟩
  · rw [add_x,par_N]
    refine mod_rep ?_
    rw [Nat.cast_add,← sig_add]
    exact R.x.add R'.x
  · rw [add_x,par_N]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  exact flag_room hr hg (fun k hk ↦ ⟨room_sum (R.room k hk).1 (R'.room k hk).1,
    room_sum (R.room k hk).2 (R'.room k hk).2⟩) z

theorem Rep.sub (R : Rep n a c ρ γ) (R' : Rep n d c' ρ' γ') (z : (a.sub (par n) d).b = 0) :
    Rep n (a.sub (par n) d) (fun k ↦ c k-c' k) (fun k ↦ ρ k+ρ' k) (fun k ↦ γ k+γ' k) := by
  have hr : (a.sub (par n) d).r = dig 384 n fun k ↦ ρ k+ρ' k := by rw [sub_r,R.r,R'.r,dig_add]
  have hg : (a.sub (par n) d).g = dig 384 n fun k ↦ γ k+γ' k := by rw [sub_g,R.g,R'.g,dig_add]
  refine ⟨?_,?_,hr,hg,fun k hk ↦ size_sub (R.le k hk) (R'.le k hk),?_⟩
  · rw [sub_x,par_N,← sig_sub]
    exact mod_rep (back_rep R.x R'.x R'.lt.le)
  · rw [sub_x,par_N]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  exact flag_room hr hg (fun k hk ↦ ⟨room_sum (R.room k hk).1 (R'.room k hk).1,
    room_sum (R.room k hk).2 (R'.room k hk).2⟩) z
end Stored

/-! ## 3. The laws -/

section Laws
variable {n m : ℕ} {s : ℝ} {a d : Pk} {f g : ℝ → ℝ}

theorem Rel.add (ha : Rel n m s a f) (hd : Rel n m s d g) :
    Rel n m s (a.add (par n) d) (f+g) := by
  refine ⟨ha.1.add hd.1,fun z ↦ ?_⟩
  obtain ⟨z₁,z₂⟩ := Nat.or_eq_zero_iff.mp (seal_flag z).1
  obtain ⟨c,ρ,γ,R,e⟩ := ha.2 z₁
  obtain ⟨c',ρ',γ',R',e'⟩ := hd.2 z₂
  refine ⟨_,_,_,R.add R' z,fun k hk ↦ ?_⟩
  change |tay (f+g) s k*2^112-((c k+c' k : ℤ) : ℝ)| ≤ ((ρ k+ρ' k : ℕ) : ℝ)
  rw [tay_add ha.1 hd.1,Int.cast_add,Nat.cast_add]
  exact close_add (e k hk) (e' k hk)

theorem Rel.sub (ha : Rel n m s a f) (hd : Rel n m s d g) :
    Rel n m s (a.sub (par n) d) (f-g) := by
  refine ⟨ha.1.sub hd.1,fun z ↦ ?_⟩
  obtain ⟨z₁,z₂⟩ := Nat.or_eq_zero_iff.mp (seal_flag z).1
  obtain ⟨c,ρ,γ,R,e⟩ := ha.2 z₁
  obtain ⟨c',ρ',γ',R',e'⟩ := hd.2 z₂
  refine ⟨_,_,_,R.sub R' z,fun k hk ↦ ?_⟩
  change |tay (f-g) s k*2^112-((c k-c' k : ℤ) : ℝ)| ≤ ((ρ k+ρ' k : ℕ) : ℝ)
  rw [tay_sub ha.1 hd.1,Int.cast_sub,Nat.cast_add]
  exact close_sub (e k hk) (e' k hk)
end Laws

end Domino.Motif.Eight.Arith.Pack
