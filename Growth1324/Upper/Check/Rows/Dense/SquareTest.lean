import Growth1324.Upper.Check.Rows.Dense.PackedRowTest
import Growth1324.Upper.Check.Rows.Blocks.MirroredSquare

/-! The square test with its four constants computed from the scale and the rank.

For positive `m`, `BlockZ.squareTest u m` builds a bias, a mask and a target of `4m-1` digits. In
closed form they are two powers of two and one geometric sum, so the light test needs the
numbers `u` and `m` only, and no table of constants per rank. -/
namespace RowLeaf
open Packed BlockZ

theorem digits_none (s : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i, f i = 0) → digits s n f = 0
  | 0, _, _ => rfl
  | n+1, f, h => by
      rw [digits,h 0,digits_none s n (fun i => f (i+1)) fun i => h (i+1),Nat.mul_zero]

/-- One selected digit. -/
theorem digits_spike (s v : ℕ) : ∀ (n c : ℕ) (sel : ℕ → Bool), c < n →
    (∀ i, sel i = decide (i = c)) →
    digits s n (fun i => if sel i then v else 0) = v * 2^(s*c)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n+1, 0, sel, _, h => by
      rw [digits,digits_none s n _ fun i => ?_,h 0]
      · simp
      · rw [h (i+1)]
        simp
  | n+1, c+1, sel, hc, h => by
      rw [digits,digits_spike s v n c (fun i => sel (i+1)) (Nat.lt_of_succ_lt_succ hc)
        fun i => ?_,h 0]
      · rw [Nat.mul_succ,Nat.pow_add]
        simp only [Nat.zero_ne_add_one,decide_false,Bool.false_eq_true,ite_false,Nat.zero_add]
        ring
      · rw [h (i+1)]
        exact decide_eq_decide.mpr Nat.succ_inj

theorem digits_flat (s v : ℕ) : ∀ n : ℕ, digits s n (fun _ => v) = v * P9Leaf.rep (2^s) n
  | 0 => (Nat.mul_zero v).symm
  | n+1 => by
      rw [digits,digits_flat s v n,P9Leaf.rep_head]
      ring

theorem rep_div {S : ℕ} (hS : 1 ≤ S) (n : ℕ) :
    (2^(S*n)-1) / (2^S-1) = P9Leaf.rep (2^S) n := by
  have two : 2 ≤ 2^S := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^S := Nat.pow_le_pow_right (by decide) hS
  rw [P9Leaf.rep,Nat.geomSum_eq two,← pow_mul]

theorem bias_eq (u n : ℕ) :
    BlockZ.bias u n = ((2^u * ((2^((u+1)*n)-1) / (2^(u+1)-1)) : ℕ) : ℤ) := by
  rw [rep_div (Nat.succ_pos u),← digits_flat,cast_digits]
  rfl

theorem half_mask (u : ℕ) : 2^(u+1) - 2^u = 2^u := by
  rw [Nat.pow_succ]
  omega

/-- The square test of every positive rank, for any two integers. -/
theorem square_eq (u : ℕ) {m : ℕ} (hm : 0 < m) (y q : ℤ) :
    squareTest u m y q = ballAt u m y q := by
  have at' : 2*m-1 < 2*m+2*m-1 := by omega
  have len : 2*m+2*m-1 = 4*m-1 := by omega
  have mid (i : ℕ) : BlockZ.middle m i = decide (i = 2*m-1) := rfl
  have k : BlockZ.mask u (2*m+2*m-1) (BlockZ.middle m) (fun _ => u) = 2^u * 2^((u+1)*(2*m-1)) := by
    rw [BlockZ.mask]
    simp only [half_mask]
    exact digits_spike _ _ _ _ _ at' mid
  have a : target u (2*m+2*m-1) (BlockZ.middle m) = 2^u * 2^((u+1)*(2*m-1)) :=
    digits_spike _ _ _ _ _ at' mid
  rw [squareTest,ite_eq_right hm.ne']
  dsimp only
  rw [k,a,len,bias_eq,test,Bool.eq_iff_iff,decide_eq_true_eq]
  unfold ballAt
  simp only [P9Leaf.force_eq]
  rw [Nat.beq_eq]
  exact Iff.rfl

end RowLeaf
