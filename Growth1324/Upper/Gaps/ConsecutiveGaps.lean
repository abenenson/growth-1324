import Growth1324.Upper.Gaps.Events

open Filter Topology Signed Signed.Gap Signed.Gap.RealGap Contour Scan Bridge GapHistory
noncomputable section
namespace ScanHistory
variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias) {α : ℚ}

/-- Two consecutive gaps. The first stop saves seven, the second sees a fresh
reserve. Their open counts have independent lengths. -/
def pair (α : ℚ) (X : Reserve n → ℝ) (i : Fin n) (p : List ℕ × List ℕ) :=
  (probability e b α (events p.1) i : ℝ) *
    stopped (reserve e b) α X (0,finalSite e p.1 i) p.2

def hand (α : ℚ) (X : Reserve n → ℝ) (i : Fin n) := value α (B e b) X (0,i)

theorem remainsFree (w : List ℕ) : finalFloor w 7 = some 7 := by
  induction w with
  | nil => rfl
  | cons t w ih => rw [finalFloor,(Floor.saturated 7 t (by simp)).2,Option.bind_some,ih]

theorem realTrace (α : ℚ) (i : Fin n) (p : List ℕ × List ℕ) (rs : List Floor.R) :
    pair e b α (fun _ ↦ 1) i p =
      (execute e b α (events p.1 ++ events p.2) (7::rs) i : ℝ) := by
  rw [← executeSuffix, reservePayment, remainsFree, Option.elim_some, pair]
  have h := executeSuffix e b α [] (7::rs) 0 (finalSite e p.1 i) p.2
  simp only [List.append_nil,execute,Rat.cast_one] at h
  rw [h]

theorem pairAbs (ha : 0 < α) (hb : α ≤ 1) (X : Reserve n → ℝ) (i : Fin n)
    (p : List ℕ × List ℕ) :
    |pair e b α X i p| = pair e b α (fun j ↦ |X j|) i p := by
  have a : (0 : ℝ) ≤ probability e b α (events p.1) i :=
    Rat.cast_nonneg.mpr (Invariant.positive e b ha.le hb _ _)
  rw [pair,pair,abs_mul,abs_of_nonneg a,absStopped _ ha hb]

theorem pairedSum (ha : 0 < α) (hb : α ≤ 1) (X : Reserve n → ℝ) (i : Fin n) :
    HasSum (pair e b α X i) (value α (G e b) (hand e b α X) i) := by
  let g := fun (Y : Reserve n → ℝ) (w : List ℕ) ↦
    (probability e b α (events w) i : ℝ) * hand e b α Y (finalSite e w i)
  have a (Y : Reserve n → ℝ) (w : List ℕ) :
      HasSum (fun v ↦ pair e b α Y i (w,v)) (g Y w) :=
    (GapHistory.all (reserve e b) ha hb Y (0,finalSite e w i)).mul_left _
  let A := fun j ↦ |X j|
  refine GapHistory.flatten (Equiv.sigmaEquivProd _ _) _ (g := g X) (u := g A) (a X) ?_
    (freeSum e b ha hb (hand e b α A) i).summable (freeSum e b ha hb (hand e b α X) i)
  exact fun w ↦ (a A w).congr_fun fun v ↦ pairAbs e b ha hb X i (w,v)

theorem pairedAbsolute (ha : 0 < α) (hb : α ≤ 1) (X : Reserve n → ℝ) (i : Fin n) :
    HasSum (fun p ↦ |pair e b α X i p|)
      (value α (G e b) (hand e b α (fun j ↦ |X j|)) i) :=
  (pairedSum e b ha hb _ i).congr_fun fun p ↦ pairAbs e b ha hb X i p

theorem window (ha : 0 < α) (hb : α ≤ 1) (l : Pay (Reserve n)) (i : Fin n) (r f : ℕ) :
    HasSum (fun p : List ℕ × List ℕ ↦ if p.1.length < f ∧ p.2.length < r
      then pair e b α (liftPay l) i p else 0)
      (nested α (B e b) l (G e b) r f i : ℝ) := by
  let X := liftPay l
  let Y := fun j ↦ partialPay α (B e b) X r (0,j)
  let c := fun w ↦ (probability e b α (events w) i : ℝ)
  let g := fun w : List ℕ ↦ if w.length < f then c w * Y (finalSite e w i) else 0
  let F := fun p : List ℕ × List ℕ ↦ if p.1.length < f ∧ p.2.length < r
    then pair e b α X i p else 0
  have s : Summable F := by
    refine Summable.of_abs (.of_nonneg_of_le (fun _ ↦ abs_nonneg _) ?_
      (pairedAbsolute e b ha hb X i).summable)
    intro p
    unfold F
    split
    · exact le_rfl
    rw [abs_zero]
    exact abs_nonneg _
  have outer := before (free e b) ha hb Y f i
  simp only [freePayment,freeKernel] at outer
  have eq : Y = liftPay (fun j ↦ trunc α (B e b) l r (0,j)) := by
    funext j
    exact (castTrunc r (0,j)).symm
  unfold nested
  rw [castTrunc,← eq]
  let u := Equiv.sigmaEquivProd (List ℕ) (List ℕ)
  apply u.hasSum_iff.mp
  refine HasSum.sigma_of_hasSum (g := g) outer ?_ (u.summable_iff.mpr s)
  intro w
  change HasSum (fun v ↦ F (w,v)) (g w)
  by_cases h : w.length < f
  · have a := (before (reserve e b) ha hb X r (0,finalSite e w i)).mul_left (c w)
    simpa only [F,g,h,true_and,ite_true,pair,mul_ite,mul_zero,c,Y,reserveKernel] using a
  simp [F,g,h]

theorem jointRaw (ha : 0 < α) (hb : α ≤ 1) (l : Pay (Reserve n)) (i : Fin n) :
    Tendsto (fun h : ℕ × ℕ ↦ ∑' p : List ℕ × List ℕ, if p.1.length < h.2 ∧ p.2.length < h.1
        then pair e b α (liftPay l) i p else 0)
      atTop (𝓝 (∑' p, pair e b α (liftPay l) i p)) := by
  simp only [(window e b ha hb l i _ _).tsum_eq,(pairedSum e b ha hb (liftPay l) i).tsum_eq]
  exact joint (Scan.reserveLaw e b ha hb) (Scan.freeLaw e b ha hb) l i

end ScanHistory
