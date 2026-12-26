import Growth1324.Upper.Check.SiteWalk.Boundary.BoundaryJoin

/-! Preserve the shared checks once, using one finite site loop. In
particular the rational column guard needs no product enumeration. -/
namespace BoundaryParts
open Sharded Assembly Coefficient

variable (x : Input) (c : Hoist.Cache x)

def columns {n : ℕ} (D : Tier n) (E : Expansion D) (K : Signed.Kernel (Signed.Reserve n))
    (f : Row) (i : Fin n) : Bool :=
  decide (∀ r l,
    eval f (E.F r l) = D.extra (r,i) l ∧
    eval f (E.R r l) = D.major (r,i) l ∧
    Signed.step ExactGap.alpha K (fun u => D.extra u l) (fun u => D.major u l) (r,i) ≤
      D.major (r,i) l)

def transferAt {n : ℕ} (P : Policy) (M : Transfer n) (f : Row) (i : Fin n) : Bool :=
  decide ((∀ j, lost P.width f j = mix M.H (M.z i) j) ∧
    0 ≤ eval f M.V ∧ Coefficient.sq (M.z i) ≤ eval f M.V ^ 2)

def atSite (b : PayCheck.Book x.data.n) (K : Signed.Kernel (Signed.Reserve x.data.n))
    (i : Fin x.data.n) : Bool :=
  let f := Coefficient.unpack (b.φ i)
  transferAt (x.policy true) x.transfer f i &&
    decide (∀ t, siteOK (x.policy t) f = true ∧
      columns (x.data.tiers t) (x.expansion t) K f i = true)

def sitesOnce : Bool :=
  let b := Hoist.cachedBook x c
  let K := Scan.B x.data.e (ExactGap.bias x.data.q)
  decide (∀ j : Field, j ≠ 0 → j.val < 20 → x.transfer.V j = 0) &&
    decide (∀ i, atSite x b K i = true)

theorem column_iff {I J : Type} [Fintype I] [Fintype J] (α : ℚ) (K : Signed.Kernel I)
    (F R : QMat I J) : columnOK α K F R = true ↔
    ∀ i j, Signed.step α K (fun u => F u j) (fun u => R u j) i ≤ R i j := by
  simp only [columnOK,decide_eq_true_eq]
/-- The single site loop passes exactly when the shared checks, coarse transfer and extra checks for both tiers pass. -/
theorem sitesOnce_iff :
    sitesOnce x c = true ↔
    (Coefficient.shared (Hoist.cachedBook x c) x.data.tiers x.policy x.expansion = true ∧
      factor (Hoist.cachedBook x c) (x.policy true) x.transfer = true) ∧
    ∀ t, extraOK x.data.e x.data.q (x.data.tiers t) = true := by
  unfold sitesOnce Coefficient.shared factor
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨v,h⟩
    have checks (i : Fin x.data.n) := h i
    unfold atSite at checks
    simp only [Bool.and_eq_true,decide_eq_true_eq] at checks
    refine ⟨⟨?_,v,PayCheck.all_sites.mpr (fun i => (checks i).1)⟩,?_⟩
    · intro t
      refine ⟨PayCheck.all_sites.mpr (fun i => ((checks i).2 t).1),PayCheck.all_sites.mpr ?_⟩
      intro i
      apply decide_eq_true
      intro r l
      have b := ((checks i).2 t).2
      unfold columns at b
      have a := of_decide_eq_true b r l
      exact ⟨a.1,a.2.1⟩
    intro t
    rw [extraOK,column_iff]
    rintro ⟨r,i⟩ l
    have b := ((checks i).2 t).2
    unfold columns at b
    exact (of_decide_eq_true b r l).2.2
  rintro ⟨⟨shared,v,trans⟩,extra⟩
  refine ⟨v,?_⟩
  intro i
  unfold atSite
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨PayCheck.all_sites.mp trans i,fun t => ⟨PayCheck.all_sites.mp (shared t).1 i,?_⟩⟩
  unfold columns
  apply decide_eq_true
  intro r l
  have a := of_decide_eq_true (PayCheck.all_sites.mp (shared t).2 i) r l
  have b := extra t
  rw [extraOK,column_iff] at b
  exact ⟨a.1,a.2,b (r,i) l⟩

end BoundaryParts
