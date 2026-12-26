module

public import Growth1324.Lower.Markers.Divisors.ResponseComparisons

/-! # Solving a signed sum and evaluating the actual endpoint slice -/
@[expose] public section
namespace Domino.Motif.Eight
open Weights Forest Set
noncomputable section

theorem pack_scale (r : ℝ) (B : Six) : pack (B.scale r) = r • pack B := rfl

theorem pack_inj {A B : Six} (e : pack A = pack B) : A = B := congrArg unpack e

/-- A linear combination at zero offset. The denominators are fixed throughout. -/
theorem Block.solve_mix (m : Block) (B C : Six) (r : ℝ) :
    m.solve ((B.scale r).plus C) 0 = ((m.solve B 0).scale r).plus (m.solve C 0) := by
  have e : m.empty ((B.scale r).plus C) = r*m.empty B + m.empty C := by
    simp only [Block.empty,Six.scale,Six.plus]
    ring
  have k : m.ke ((B.scale r).plus C) = r*m.ke B + m.ke C := by
    rw [Block.ke,e]
    unfold Block.ke
    ring
  have j : m.single ((B.scale r).plus C) = r*m.single B + m.single C := by
    simp only [Block.single,e,k]
    simp only [Six.plus,Six.scale]
    ring
  have q : m.kj ((B.scale r).plus C) = r*m.kj B + m.kj C := by
    simp only [Block.kj,e,j]
    ring
  have l : m.lastPart ((B.scale r).plus C) 0 = r*m.lastPart B 0 + m.lastPart C 0 := by
    simp only [Block.lastPart,k]
    simp only [Six.plus,Six.scale]
    ring
  have tr : m.treePart ((B.scale r).plus C) 0 = r*m.treePart B 0 + m.treePart C 0 := by
    simp only [Block.treePart,l,k]
    simp only [Six.plus,Six.scale]
    ring
  have tw : m.twoPart ((B.scale r).plus C) 0 = r*m.twoPart B 0 + m.twoPart C 0 := by
    simp only [Block.twoPart,l,k,q]
    simp only [Six.plus,Six.scale]
    ring
  simp only [Block.solve,Six.plus,Six.scale,Six.mk.injEq]
  refine ⟨e,j,?_,l,tr,tw⟩
  simp only [Block.valPart]
  ring

theorem Block.solve_add (m : Block) (B C : Six) :
    m.solve (B.plus C) 0 = (m.solve B 0).plus (m.solve C 0) := by
  have e (A : Six) : A.scale 1 = A := by simp [Six.scale]
  simpa only [e] using m.solve_mix B C 1

theorem Block.solve_zero (m : Block) : m.solve zeroSix 0 = zeroSix := by
  have e (A : Six) : A.plus zeroSix = A := by simp [Six.plus,zeroSix]
  have k := congrArg pack (m.solve_add zeroSix zeroSix)
  rw [e,pack_plus] at k
  apply pack_inj
  change pack (m.solve zeroSix 0) = 0
  exact (add_left_cancel (k.symm.trans (add_zero _).symm))

theorem Block.solve_smul (m : Block) (B : Six) (r : ℝ) :
    m.solve (B.scale r) 0 = (m.solve B 0).scale r := by
  have e (A : Six) : A.plus zeroSix = A := by simp [Six.plus,zeroSix]
  simpa only [e,m.solve_zero] using m.solve_mix B zeroSix r

def Block.zeroMap (m : Block) : Packed →ₗ[ℝ] Packed where
  toFun a := pack (m.solve (unpack a) 0)
  map_add' a b := congrArg pack (m.solve_add (unpack a) (unpack b))
  map_smul' r a := congrArg pack (m.solve_smul (unpack a) r)

theorem Block.solve_sum (m : Block) {ι : Type} (s : Finset ι) (B : ι → Six) :
    m.solve (sumSix s B) 0 = sumSix s (fun i ↦ m.solve (B i) 0) := by
  exact pack_inj (map_sum m.zeroMap (fun i ↦ pack (B i)) s)

variable {T Y : ℝ → ℝ} {w D s : ℝ}

theorem Turn.end_reroot (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (nz : redDiv (T w) s ≠ 0) (k : Option ℕ) (c : Bool) (u : Forest) :
    stateA k c u s (T w) = reroot s (T w) (anchored k c u (T w)) (stateW k c u s (T w)) := by
  have r := h.end_red o hs k c u
  unfold redDiv at nz
  rw [reroot,← r.value,redDiv,mul_div_cancel_left₀ _ nz]
  exact r.restore_eq

theorem Turn.end_away (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (k : Option ℕ) (a c : Forest) (hp : (siteBlock k (T w) s).Pivots)
    (nz : siteDiv k (T w) s ≠ 0) :
    stateW k true (node c a) s (T w) = away (siteBlock k (T w) s) s
      (anchored k true (node c a) (T w)) (sourceVector k a c s (T w)) := by
  have g := h.end_transfer o hs k a c
  have r := h.end_red o hs k true (node c a)
  have e := (siteBlock k (T w) s).residual hp r g
  unfold siteDiv at nz
  rw [away,e,mul_div_cancel_left₀ _ nz]
  exact (siteBlock k (T w) s).recover hp r g

end
end Domino.Motif.Eight
