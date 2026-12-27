import Growth1324.Lower.Staircase.BoundedWeight

/-! # Section 4.2, Lemma 15, chains with cells of permitted sizes -/

namespace Growth1324.Paper

open Domino

/-- Lemma 15. Each cell is stored as a permutation. Section 2.3 identifies a cell
with its plane forest. For consecutive cells, `multiplicity p r` counts all allowed
interleavings of the earlier forest in preorder with the later forest in postorder.
`tilings` sums over every choice of the first forest as well as the later ones.
`Transfer.lists` weights each forest of size `k` by `z ^ k`, including size zero
when permitted. -/
theorem packing :
    let g : ℝ := 11000001 / 1000000
    let z : ℝ := 1 / g
    Domino.stanleyWilf1324 * z < 1 →
      ∀ (s : Finset ℕ) (m : ℕ),
        Domino.Transfer.lists z s m (fun ns => (Domino.tilings ns : ℝ)) ≤
          ((1 - Domino.stanleyWilf1324 * z)⁻¹) ^ m := by
  intro g z hl s m
  have hg : 0 < g := by norm_num [g]
  have hz : 0 ≤ z := div_nonneg zero_le_one hg.le
  have hn := mul_nonneg growth_pos.le hz
  have hgeom := (summable_geometric_of_lt_one hn hl).sum_le_tsum s
    (fun k _ => pow_nonneg hn k)
  rw [tsum_geometric_of_lt_one hn hl] at hgeom
  have hpos := inv_nonneg.mpr (sub_nonneg.mpr hl.le)
  -- The sizes in xs are fixed. Only the h remaining sizes carry weights here.
  have bound (h : ℕ) (xs : List ℕ) :
      Transfer.lists z s h (fun ys => (tilings (xs ++ ys) : ℝ)) ≤
        stanleyWilf1324 ^ xs.sum * ((1 - stanleyWilf1324 * z)⁻¹) ^ h := by
    induction h generalizing xs with
    | zero =>
      have hc : (tilings xs : ℝ) ≤ (avCount xs.sum : ℝ) := Nat.cast_le.mpr (tilings_le xs)
      simpa only [Transfer.lists, List.append_nil, pow_zero, mul_one] using
        hc.trans (avCount_le_pow xs.sum)
    | succ h ih =>
      rw [Transfer.lists, pow_succ, ← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hgeom
        (mul_nonneg (pow_nonneg growth_pos.le xs.sum) (pow_nonneg hpos h)))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      have htail := ih (xs ++ [k])
      rw [List.sum_append, List.sum_singleton, pow_add] at htail
      simp only [List.append_assoc] at htail
      refine (mul_le_mul_of_nonneg_left htail (pow_nonneg hz k)).trans_eq ?_
      rw [mul_pow]
      ring
  simpa only [List.nil_append, List.sum_nil, pow_zero, one_mul] using bound m []

/-- info: 'Growth1324.Paper.packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packing

end Growth1324.Paper
