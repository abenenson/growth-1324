module

public import Growth1324.Lower.Finite.Prices.Packing.SharedColumns
public import Growth1324.Lower.Finite.Prices.Packing.SharedColumnsSound

/-! # A matched price table for an exact rational target

The root certificate uses the scaled integer directly. The cross
product checks the requested denominator without integer rounding.
The comparison `h.g*d = n*unit` ties the grid parameter to the exact target
`n/d`, with `d > 0`.
-/
@[expose] public section
namespace Domino.Checker.Direct.Chart

def rationalTarget (n d : Nat) (h : Params) : Bool :=
  decide (0 < d ∧ 4*unit < h.g ∧ h.g*d = n*unit ∧
    h.root.lo ≤ iter h.g 48 ∧ unit ≤ h.root.hi ∧
    h.root.hi+h.root.hi < h.g ∧ h.root.hi*h.root.hi ≤ h.g*(h.root.hi-unit))

end Domino.Checker.Direct.Chart

end

/-! # Rational targets for the packed chart

The checker certifies the exact reciprocal by cross multiplication.
The two different comparisons use the same lower prices. The ordered
conclusions include the reverse direction and both empty profiles.
-/
@[expose] public section
namespace Domino.Checker.Direct.Chart
open Cuts Cuts.Jump Real
noncomputable section

variable {n d : ℕ} {h : Params}

/-- A successful rational check identifies the true root and the series variable. -/
theorem rationalTarget_ok (ok : rationalTarget n d h = true) :
    SmallRoot h.g (small h.g) ∧ h.Valid (small h.g) ∧ rate h.g = (d:ℝ)/n := by
  simp only [rationalTarget,decide_eq_true_eq] at ok
  obtain ⟨hd,hg,he,hl,hb,hs,hu⟩ := ok
  have root := small_ok hg
  refine ⟨root,⟨⟨le_trans (by exact_mod_cast hl) (root.lower 48),root.upper hb hs hu⟩,hs⟩,?_⟩
  have hp : 0 < h.g := by omega
  have hn : 0 < n := by
    by_contra! hn
    rw [show n = 0 by omega,zero_mul] at he
    exact (Nat.mul_pos hp hd).ne' he
  unfold rate
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm,mul_comm (d:ℝ)]
  exact_mod_cast he.symm

variable {ps : List (Code × Mark)}

/-- Turn a lower triangular series inequality into every ordered comparison. -/
theorem fromTriangle {g : ℕ} {r : ℝ} (root : SmallRoot g r)
    (legal : ∀ i, Whole (ps.get i).1)
    (paired_le : Scores (Values.solution g r) g r ps) :
    (menu ps legal).Checked (rate g) (den g r) := by
  let b := menu ps legal
  have lower (i j : Fin ps.length) (le : j ≤ i) :
      b.budget i * b.budget j * exp (b.score i j) ≤
        paired (rate g) (den g r) (b.code i) (b.code j) := by
    have hi : (ps.get i,i.val) ∈ ps.zipIdx := by
      exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)
    have hj : ps.get j ∈ ps.take (i.val+1) := by
      apply List.mem_of_getElem? (i := j.val)
      rw [List.getElem?_take_of_lt (Nat.lt_succ_of_le le)]
      exact List.getElem?_eq_getElem j.isLt
    have bound := paired_le _ hi _ hj
    rw [pairing root (legal i) (legal j)] at bound
    exact bound
  intro i j
  rcases le_total j i with e|e
  · exact lower i j e
  have sym : b.score i j = b.score j i := by
    rw [show b = menu ps legal from rfl,score_eq,score_eq]
    ring
  rw [paired_flip root,mul_comm ((menu ps legal).budget i),sym]
  exact lower j i e

/-- The price table may use any scale-compatible target and any routing hints. -/
theorem fromLedger {g : Grid} {x y : Code → ℕ} {f : Quote}
    (ok : rationalTarget n d h = true) (legal : ∀ i, Whole (ps.get i).1)
    (cells : g.verify h = true) (payment : authenticate ps f h (g.cache x y) = true)
    (charges : compareAll ps f Chord.check = true) :
    (menu ps legal).Checked ((d:ℝ)/n) ((n:ℝ)/d - joint ((d:ℝ)/n) [] []) := by
  obtain ⟨root,valid,eq⟩ := rationalTarget_ok ok
  have law := Values.solves h.g (small h.g)
  have m : Model h (g.cache x y) (Values.solution h.g (small h.g)) (small h.g) :=
    ⟨law,valid,Grid.safe law valid cells x y⟩
  have result := fromTriangle root legal (interpolated m payment charges)
  rwa [den_eq root,eq,inv_div] at result

end
end Domino.Checker.Direct.Chart
