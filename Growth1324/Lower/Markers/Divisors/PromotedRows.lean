module

public import Growth1324.Lower.Markers.Divisors.EndpointSum

/-! # The common linear map for promoted rows -/
@[expose] public section
namespace Domino.Motif.Eight
open Weights Forest
noncomputable section

def Jmap (s t : ℝ) : Packed →ₗ[ℝ] ℝ where
  toFun P := chosen.J s t (unpack P)
  map_add' P Q := by
    change chosen.J s t ((unpack P).plus (unpack Q)) = _
    simp only [J,Six.plus]
    ring
  map_smul' r P := by
    change chosen.J s t ((unpack P).scale r) = r * _
    simp only [J,Six.scale]
    ring

theorem J_mix (s t r : ℝ) (P Q : Six) :
    chosen.J s t ((P.scale r).plus Q) = r*chosen.J s t P + chosen.J s t Q := by
  simp only [J,Six.scale,Six.plus]
  ring

theorem away_mix (m : Block) (s r b c : ℝ) (B C : Six) :
    away m s (r*b+c) ((B.scale r).plus C) =
      ((away m s b B).scale r).plus (away m s c C) := by
  have h : m.rhs s ((B.scale r).plus C) (r*b+c) / m.divisor s =
      r*(m.rhs s B b / m.divisor s) + m.rhs s C c / m.divisor s := by
    rw [Block.rhs,m.solve_mix,J_mix]
    unfold Block.rhs
    ring
  unfold away
  rw [h,m.solve_offset,m.solve_offset B,m.solve_offset C,m.solve_mix]
  apply pack_inj
  simp only [pack_plus,pack_scale,add_smul,smul_add,mul_smul]
  abel

theorem reroot_mix (s t r b c : ℝ) (P Q : Six) :
    reroot s t (r*b+c) ((P.scale r).plus Q) =
      ((reroot s t b P).scale r).plus (reroot s t c Q) := by
  have e (x y : ℝ) :
      restore t (r*x+y) ((P.scale r).plus Q) =
        ((restore t x P).scale r).plus (restore t y Q) := by
    simp only [restore,Six.scale,Six.plus,Six.mk.injEq]
    exact ⟨trivial,by ring,trivial,by ring,by ring,by ring⟩
  unfold reroot
  rw [J_mix,← e]
  congr 1
  ring

def finishV (z : Point) (B : Six) (b : ℝ) (F : Six) : Six :=
  let W := away (frozenBlock (some 0) z) z.1 b B
  let A := reroot z.1 z.2.1 b W
  (W.scale chosen.x).plus (((A.cat (lastSix z.1 z.2.1)).plus F).scale z.2.1)

theorem promote_eq_finish (z : Point) (d : ℕ) (a c : Forest) (get : Forest → Six) :
    promoteModel z (some d) a c get =
      finishV z (frozenSource z (some d) a c get)
        (anchored (some d) true (node c a) z.2.1) (frozenVector z (some d) a c) := rfl

theorem cat_mix (P Q L : Six) (r : ℝ) :
    ((P.scale r).plus Q).cat L = ((P.cat L).scale r).plus (Q.cat L) := by
  simp only [Six.cat,Six.plus,Six.scale,Six.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

abbrev VInput := Packed × ℝ × Packed

def applyV (z : Point) (v : VInput) : Packed :=
  pack (finishV z (unpack v.1) v.2.1 (unpack v.2.2))

theorem applyV_mix (z : Point) (r : ℝ) (p q : VInput) :
    applyV z (r • p + q) = r • applyV z p + applyV z q := by
  obtain ⟨B,b,F⟩ := p
  obtain ⟨C,c,G⟩ := q
  change pack (finishV z (((unpack B).scale r).plus (unpack C)) (r*b+c)
    (((unpack F).scale r).plus (unpack G))) =
    r • pack (finishV z (unpack B) b (unpack F)) + pack (finishV z (unpack C) c (unpack G))
  dsimp only [finishV]
  rw [away_mix,reroot_mix,cat_mix]
  simp only [pack_plus,pack_scale,smul_add]
  rw [smul_comm chosen.x r,smul_comm z.2.1 r,smul_comm z.2.1 r]
  abel

/-- This map is defined even at a singular divisor. Its use to recover a state
requires the separate nonvanishing hypotheses of the slice lemmas. -/
def promoted_linear (z : Point) : VInput →ₗ[ℝ] Packed where
  toFun := applyV z
  map_add' p q := by simpa only [one_smul] using applyV_mix z 1 p q
  map_smul' r p := by
    have k := applyV_mix z 1 0 0
    simp only [one_smul,add_zero] at k
    have e : applyV z 0 = 0 := add_left_cancel (k.symm.trans (add_zero _).symm)
    simpa only [add_zero,e,RingHom.id_apply] using applyV_mix z r p 0

def gammaV (z : Point) : Packed := pack (finishV z zeroSix 1 zeroSix)

theorem finishV_split (z : Point) (B F : Six) (b : ℝ) :
    pack (finishV z B b F) = pack (finishV z B 0 F) + b • gammaV z := by
  change promoted_linear z (pack B,b,pack F) = promoted_linear z (pack B,0,pack F) +
    b • promoted_linear z (0,1,0)
  rw [← map_smul,← map_add]
  simp

end
end Domino.Motif.Eight
