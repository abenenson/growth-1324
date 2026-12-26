module

public import Growth1324.Lower.Finite.Prices.Layout.ChartLayout
public import Growth1324.Lower.Finite.Prices.Cuts.SharedCuts
public import Growth1324.Lower.Finite.Prices.Cuts.CutTest
public import Growth1324.Lower.Finite.Blocks.RepresentativePrices

/-! # A verified rectangular chart supplies all ordered prices

Given a small root, valid parameters, a verified chart and whole profiles, the triangular price tests suffice.
The real paired kernel is symmetric, as is the coordinate dot
product. The result uses the price interface of the deletion and
backward renewal proofs.
-/
@[expose] public section
namespace Domino.Checker.Direct.Chart
open Cuts Cuts.Jump Real
noncomputable section

variable {ps : List (Code × Mark)} {g : Grid} {h : Params}
    {r : ℝ} {x y : Code → ℕ}

def menu (ps : List (Code × Mark)) (legal : ∀ i, Whole (ps.get i).1) :
    Prices (Fin ps.length) where
  code i := (ps.get i).1
  budget i := ((ps.get i).2.budget : ℝ)/scale
  score i j := ((dot (ps.get i).2 (ps.get j).2 : ℤ) : ℝ)/scale
  complete := legal
  nn _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

def xCoord (i : Fin ps.length) := ((ps.get i).2.x : ℝ)/100000000
def yCoord (i : Fin ps.length) := ((ps.get i).2.y : ℝ)/100000000

theorem score_eq (legal : ∀ i, Whole (ps.get i).1) (i j : Fin ps.length) :
    (menu ps legal).score i j = xCoord (ps := ps) i * xCoord (ps := ps) j +
      yCoord (ps := ps) i * yCoord (ps := ps) j := by
  simp only [menu,dot,scale,xCoord,yCoord,Int.cast_add,Int.cast_mul,Nat.cast_ofNat]
  ring

theorem scores (root : SmallRoot h.g r) (hr : h.Valid r) (cells : g.verify h = true)
    (passed : g.prices h x y ps = true) (legal : ∀ i, Whole (ps.get i).1) :
    (menu ps legal).Checked (rate h.g) (den h.g r) := by
  have law := Values.solves h.g r
  have m : Model h (g.cache x y) (Values.solution h.g r) r :=
    ⟨law,hr,Grid.safe law hr cells x y⟩
  let b := menu ps legal
  have lower (i j : Fin ps.length) (le : j ≤ i) :
      b.budget i * b.budget j * exp (b.score i j) ≤
        paired (rate h.g) (den h.g r) (b.code i) (b.code j) := by
    have hi : (ps.get i,i.val) ∈ ps.zipIdx := by
      exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)
    have hj : ps.get j ∈ ps.take (i.val+1) := by
      apply List.mem_of_getElem? (i := j.val)
      rw [List.getElem?_take_of_lt (Nat.lt_succ_of_le le)]
      exact List.getElem?_eq_getElem j.isLt
    have ok := List.all_eq_true.mp (List.all_eq_true.mp passed _ hi) _ hj
    obtain ⟨v,hv,hs⟩ := test_sound ok
    have l := m.lhs_ok hv
    rw [pairing root (legal i) (legal j)] at l
    exact hs.trans l
  intro i j
  rcases le_total j i with e|e
  · exact lower i j e
  have sym : b.score i j = b.score j i := by
    rw [show b = menu ps legal from rfl,score_eq,score_eq]
    ring
  rw [paired_flip root,mul_comm ((menu ps legal).budget i),sym]
  exact lower j i e

end
end Domino.Checker.Direct.Chart
