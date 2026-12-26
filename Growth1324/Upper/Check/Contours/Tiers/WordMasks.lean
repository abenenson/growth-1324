import Growth1324.Upper.Rounding.Order.PackingGuards

/-! Bounded words with thirty zero padding bits in each field.
The digit expansion is used only in the proof. -/
namespace Fused
open Packed Folded.Order

theorem expansion (s k w : ℕ) (bound : w < 2^(s*k)) :
    ∃ g, w = digits s k g ∧ ∀ j, j < k → g j < 2^s := by
  induction k generalizing w with
  | zero =>
    simp only [Nat.mul_zero,pow_zero] at bound
    exact ⟨fun _ => 0,by simp [digits,show w = 0 by omega],fun j hj => by omega⟩
  | succ k ih =>
    rw [Nat.mul_succ,pow_add] at bound
    have pos := Nat.two_pow_pos s
    obtain ⟨g,eq,fit⟩ := ih (w / 2^s) ((Nat.div_lt_iff_lt_mul pos).mpr bound)
    refine ⟨fun j => Nat.casesOn (motive := fun _ => ℕ) j (w % 2^s) g,?_,?_⟩
    · rw [digits]
      change w = w % 2^s + 2^s * digits s k g
      rw [← eq,Nat.mod_add_div]
    rintro (_|j) hj
    · exact Nat.mod_lt _ pos
    exact fit j (Nat.lt_of_succ_lt_succ hj)

theorem geometric (s a k : ℕ) :
    low s k a * (2^s - 1) = (2^(s*k) - 1) * (2^a - 1) := by
  unfold low
  induction k with
  | zero => simp [digits]
  | succ k ih =>
    have mul := Nat.mul_le_mul_left (2^s) (Nat.two_pow_pos (s*k))
    have step : 2^(s*(k+1)) - 1 = (2^s-1) + 2^s * (2^(s*k)-1) := by
      rw [Nat.mul_succ,Nat.add_comm (s*k),pow_add,Nat.mul_sub,Nat.mul_one]
      have := Nat.two_pow_pos s
      omega
    rw [digits,step,Nat.add_mul,Nat.mul_assoc,ih]
    ring

def limit (a k : ℕ) : ℕ := 2^((30+a)*k)

def highMask (a k : ℕ) : ℕ :=
  let allBits := limit a k - 1
  allBits ^^^ (allBits * (2^a - 1) / (2^(30+a) - 1))

def maskedWord (a k w : ℕ) : Bool :=
  decide (w < limit a k ∧ (w &&& highMask a k) = 0)

theorem high_iff {a k w : ℕ} (bound : w < limit a k) :
    (w &&& highMask a k) = 0 ↔ (w &&& low (30+a) k a) = w := by
  have pos : 0 < 2^(30+a)-1 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 0 < 30+a by omega)
    rw [pow_zero] at this
    omega
  dsimp only [highMask,limit]
  unfold limit at bound
  rw [← geometric,Nat.mul_div_cancel _ pos,Nat.and_xor_distrib_left,
    Nat.and_two_pow_sub_one_of_lt_two_pow bound]
  constructor
  · intro h
    have eq := congrArg (fun z : ℕ => w ^^^ z) h
    simpa only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero] using eq
  intro h
  rw [h,Nat.xor_self]

theorem masked_iff (P : Plan) (k w : ℕ) :
    maskedWord P.a k w = true ↔ goodWord P k w = true := by
  rw [maskedWord,decide_eq_true_eq,good_iff]
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show P.a ≤ 30+P.a by omega)
  have pos := Nat.two_pow_pos P.a
  have mask : ∀ j : ℕ, j < k → (2:ℕ)^P.a-1 < 2^(30+P.a) := fun _ _ => by omega
  constructor
  · rintro ⟨bound,clearBits⟩
    obtain ⟨g,eq,fit⟩ := expansion (30+P.a) k w bound
    have rep := ((high_iff bound).mp clearBits).symm
    rw [eq] at rep
    unfold low at rep
    rw [digits_and fit (g := fun _ => 2^P.a-1) mask] at rep
    simp only [Nat.and_two_pow_sub_one_eq_mod] at rep
    refine ⟨fun i => (g i % 2^P.a : ℕ) - P.bias,?_,?_⟩
    · unfold Encodes
      rw [eq,rep,cast_digits]
      simp only [sub_add_cancel]
    intro j _
    simp only [sub_add_cancel,base]
    exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (Nat.mod_lt _ pos)⟩
  rintro ⟨v,enc,hv⟩
  let g := fun j => (v j + P.bias).toNat
  have small (j : ℕ) (hj : j < k) : g j < 2^P.a := by
    have hh := hv j hj
    dsimp only [base] at hh
    unfold g
    omega
  have fit (j : ℕ) (hj : j < k) := (small j hj).trans_le le
  have eq : w = digits (30+P.a) k g := repr_digits enc (widen hv)
  have bound : w < limit P.a k := eq.symm ▸ digits_lt fit
  refine ⟨bound,(high_iff bound).mpr ?_⟩
  unfold low
  rw [eq,digits_and fit (g := fun _ => 2^P.a-1) mask]
  apply Int.ofNat_inj.mp
  rw [cast_digits,cast_digits]
  exact pack_eq fun j hj => congrArg (Nat.cast : ℕ → ℤ)
    (Nat.and_two_pow_sub_one_of_lt_two_pow (small j hj))

end Fused
