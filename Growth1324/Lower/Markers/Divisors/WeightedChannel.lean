module

public import Growth1324.Lower.Markers.Divisors.PromotedRows

/-! # Two evaluations of the same weighted promoted channel -/
@[expose] public section
namespace Domino.Motif.Eight
open Weights Forest Finset Set Checker.Direct.Cuts
noncomputable section

variable {m : Menu} (f : Frozen m) {E G : Type} [AddCommMonoid E] [Module ℝ E]
  [AddCommMonoid G] [Module ℝ G]

def tollSum (X : ℕ → Forest → E) : E :=
  ∑ d ∈ range 5, ∑ u ∈ (f.rates d).support, (f.rates d).toll u • X d u

theorem toll_map (L : E →ₗ[ℝ] G) (X : ℕ → Forest → E) :
    L (tollSum f X) = tollSum f (fun d u ↦ L (X d u)) := by
  simp only [tollSum,map_sum,map_smul]

theorem toll_congr {X Y : ℕ → Forest → E} (h : ∀ d u, u ≠ nil → X d u = Y d u) :
    tollSum f X = tollSum f Y := by
  refine sum_congr rfl fun d _ ↦ sum_congr rfl fun u hu ↦ ?_
  rw [h d u (mem_erase.mp hu).1]

def betaV (t : ℝ) : ℝ := tollSum f (fun d u ↦ anchored (some d) true u t)

def sliceB (s t : ℝ) (d : ℕ) : Forest → Six
  | nil => zeroSix
  | node c a => sourceVector (some d) a c s t

def weightedB₁ (s t : ℝ) : Six := unpack (tollSum f (fun d u ↦ pack (sliceB s t d u)))

/-- Input to the one solve. No promoted anchor is an argument. -/
def readBeta (s t : ℝ) (B : Six) : ℝ :=
  chosen.J s t ((siteBlock (some 0) t s).solve B 0) / chosen.cs s t

def readMap (s t : ℝ) : Packed →ₗ[ℝ] ℝ :=
  (chosen.cs s t)⁻¹ • ((Jmap s t).comp (siteBlock (some 0) t s).zeroMap)

theorem readMap_apply (s t : ℝ) (B : Packed) :
    readMap s t B = readBeta s t (unpack B) := by
  change (chosen.cs s t)⁻¹ * chosen.J s t ((siteBlock (some 0) t s).solve (unpack B) 0) =
    _ / chosen.cs s t
  rw [div_eq_mul_inv,mul_comm]

variable {T Y : ℝ → ℝ} {w D s : ℝ}

/-- Any interior promoted zero with pivots suffices. -/
theorem Turn.betaV_at (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (hp : (siteBlock (some 0) (T w) s).Pivots)
    (hz : siteDiv (some 0) (T w) s = 0) :
    betaV f (T w) = readBeta s (T w) (weightedB₁ f s (T w)) := by
  unfold weightedB₁ betaV
  rw [← readMap_apply,toll_map]
  apply toll_congr
  intro d u hu
  cases u with
  | nil => exact (hu rfl).elim
  | node c a =>
    rw [readMap_apply]
    exact h.end_cancel o hs (some d) a c hp hz

def rowB (z : Point) (d : ℕ) : Forest → Six
  | nil => zeroSix
  | node c a => frozenSource z (some d) a c (promotedU z (nodes (node c a)))

def rowF (z : Point) (d : ℕ) : Forest → Six
  | nil => zeroSix
  | node c a => frozenVector z (some d) a c

def weightedB (z : Point) : Six := unpack (tollSum f (fun d u ↦ pack (rowB z d u)))
def weightedF (z : Point) : Six := unpack (tollSum f (fun d u ↦ pack (rowF z d u)))

def rowInput (z : Point) (d : ℕ) (u : Forest) : VInput :=
  (pack (rowB z d u),anchored (some d) true u z.2.1,pack (rowF z d u))

theorem rowInput_sum (z : Point) :
    tollSum f (rowInput z) = (pack (weightedB f z),betaV f z.2.1,pack (weightedF f z)) := by
  apply Prod.ext
  · simp only [tollSum,Prod.fst_sum,Prod.smul_fst,rowInput]
    rfl
  apply Prod.ext
  · simp only [tollSum,Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst,rowInput]
    rfl
  · simp only [tollSum,Prod.snd_sum,Prod.smul_snd,rowInput]
    rfl
/-- Evaluate the toll-weighted promoted rows in one solve using the weighted inputs and anchor. -/
theorem promoted_weighted (z : Point) :
    tollSum f (fun d u ↦ pack (promotedV z d u)) =
      pack (finishV z (weightedB f z) (betaV f z.2.1) (weightedF f z)) := by
  have eq : tollSum f (fun d u ↦ pack (promotedV z d u)) =
      tollSum f (fun d u ↦ promoted_linear z (rowInput z d u)) := by
    apply toll_congr
    intro d u hu
    cases u with
    | nil => exact (hu rfl).elim
    | node c a => rfl
  rw [eq,← toll_map,rowInput_sum]
  rfl

end
end Domino.Motif.Eight
