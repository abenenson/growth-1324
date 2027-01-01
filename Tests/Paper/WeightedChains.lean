module

public import Growth1324.Lower.DecoratedStacks
public import Tests.Paper.OneLimit

@[expose] public section

/-! # The lower bound, the proposition on weighted chains

`Chain H F` consists of the chains F₁, …, F_H of forests with F₁ = F and of one allowed interleaving of F_i and
F_{i+1} for 1 ≤ i ≤ H, where F_{H+1} is empty. For H = 0 there is one chain, and it belongs to the empty forest. The
chain `cover c` has in addition the interleaving of the empty forest F₀ and F₁, which is determined. For a chain c,
`N c` is the sum of the numbers |F_i| and `d (cover c)` the sum of the numbers k(s_i) for 0 ≤ i ≤ H. -/

open Growth1324.Lower TreeGaps DecoratedStacks
open Domino (stanleyWilf1324)

/-- The proposition on weighted chains. Let 0 < r < p < 1 and L ≤ 1/p², and let H ≥ 0. Here `Z H F r` is Z_H(F) and
`DecoratedStacks.B r F` is β_r(F). The first three clauses are the definitions of Z_H(F), of Z_0(F) and of β_r(F).
(a) The series of the numbers (t+1)^(3H+5) (r/p)^t converges.
(b) Each Z_H(F) is a convergent sum, the sum of all Z_H(F) converges, and it is at most the series in (a).
(c) For every forest F the sum over all forests G and all allowed interleavings s of F and G converges, and
Z_{H+1}(F) = β_r(F) ∑_G ∑_s (1-r)^g(s) Z_H(G). -/
theorem PaperLower.proposition_chains {r p : ℝ} (hr : 0 < r) (lt : r < p) (hp : p < 1)
    (rate : stanleyWilf1324 ≤ 1 / p ^ 2) (H : ℕ) :
    (∀ F : Forest, Z H F r =
      ∑' c : Chain H F, r ^ (2 * DecoratedStacks.N c) * ((1 - r) ^ DecoratedStacks.d (cover c))⁻¹) ∧
    (∀ F : Forest, Z 0 F r = if F = [] then 1 else 0) ∧
    (∀ F : Forest, DecoratedStacks.B r F = r ^ (2 * size F) / (1 - r) ^ (2 * F.length)) ∧
    (Summable fun t : ℕ ↦ ((t : ℝ) + 1) ^ (3 * H + 5) * (r / p) ^ t) ∧
    (∀ F : Forest, Summable fun c : Chain H F ↦
      r ^ (2 * DecoratedStacks.N c) * ((1 - r) ^ DecoratedStacks.d (cover c))⁻¹) ∧
    (Summable fun F : Forest ↦ Z H F r) ∧
    ∑' F : Forest, Z H F r ≤ ∑' t : ℕ, ((t : ℝ) + 1) ^ (3 * H + 5) * (r / p) ^ t ∧
    ∀ F : Forest,
      (Summable fun j : Σ G : Forest, {s // Legal F G s} ↦ (1 - r) ^ gaps F j.1 j.2.val * Z H j.1 r) ∧
      Z (H + 1) F r = DecoratedStacks.B r F *
        ∑' G : Forest, ∑' s : {s // Legal F G s}, (1 - r) ^ gaps F G s.val * Z H G r := by
  have a : Subcritical r p := ⟨hr,lt,hp,PaperLower.limit_eq.trans_le rate⟩
  have pays (F : Forest) (c : Chain H F) :
      pay r c = r ^ (2 * DecoratedStacks.N c) * ((1 - r) ^ DecoratedStacks.d (cover c))⁻¹ := by
    have same : DecoratedStacks.N (cover c) = DecoratedStacks.N c := by
      rw [cover,DecoratedStacks.N,show size [] = 0 from rfl,zero_add]
    rw [DecoratedStacks.pay,reward,same,w,inv_pow]
  have major : majorant (H + 2) r p = fun t : ℕ ↦ ((t : ℝ) + 1) ^ (3 * H + 5) * (r / p) ^ t := by
    funext t
    rw [majorant,show 3 * (H + 2) - 1 = 3 * H + 5 by omega]
  have gap (F G : Forest) (s : {s // Legal F G s}) : V r F G s.val = (1 - r) ^ gaps F G s.val :=
    V_eq (lt.trans hp) (join_iff.mpr s.property.1)
  refine ⟨fun F ↦ tsum_congr (pays F),fun F ↦ Z_zero F r,fun _ ↦ rfl,major ▸ majorant_summable a (H + 2),
    fun F ↦ (pay_summable a H F).congr (pays F),Z_summable a H,major ▸ Z_bound a H,fun F ↦ ⟨?_,?_⟩⟩
  · exact (head_summable a H F).congr fun j ↦ by rw [gap F j.1 j.2]
  · rw [Z_succ_rows a]
    congr 1
    exact tsum_congr fun G ↦ tsum_congr fun s ↦ by rw [gap F G s]

/-- info: 'PaperLower.proposition_chains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.proposition_chains
