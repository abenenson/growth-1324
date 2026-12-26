import Tests.Upper.Receipts.Evidence
import Tests.Upper.Receipts.Masks
import Tests.Upper.Basis.BasisRefusals

/-! Structural identity is a separate check. Neither arithmetic nor a zero sum
determines how many reserve columns the sender intended. -/
namespace GaugeIdentity
open Gauge PayTab

def widthOK (expected actual : ℕ) : Bool := decide (actual = expected)

def widths (expected : Bool → ℕ) (p : Packet) :=
  decide (∀ t, widthOK (expected t) (p.sheets t).l = true)

theorem rejectWidth (expected : Bool → ℕ) (p : Packet) (t : Bool)
    (bad : (p.sheets t).l ≠ expected t) : widths expected p = false := by
  apply Bool.eq_false_of_not_eq_true
  intro h
  exact bad (of_decide_eq_true (of_decide_eq_true h t))

theorem rejectPadding (expected : Bool → ℕ) (p : Packet) (t : Bool)
    (pad : (p.sheets t).l = expected t + 1) : widths expected p = false :=
  rejectWidth expected p t (by rw [pad]; exact Nat.succ_ne_self _)

theorem projected (p : Packet) (t : Bool) :
    ((input p).data.tiers t).l = (p.sheets t).l := rfl

variable (p : Packet) (v : TreeCache (input p)) (C : PayShare.Columns)
  {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}

theorem wrongShift (h : Evidence p v C d cc cap ns) (δ : Bool → ℕ)
    (t : Bool) (bad : δ t ≠ 40) : ¬ BasisHeader.Checked (input p) v C (tables p) δ :=
  fun a => bad (congrFun (GaugeTests.uniqueShift p v C h δ a) t)

theorem wrongLayout (t : Bool)
    (bad : (tables p t).σF + (p.layout t).a ≠ (p.layout t).r + 1) :
    ¬ Evidence p v C d cc cap ns := by
  intro h
  exact bad ((Unified.scales_iff _).mp (Unified.guarded _ t (h.work.sides t))).2.2

theorem inverse (h : Evidence p v C d cc cap ns) (t : Bool)
    (i : Fin 26) (j : Fin (p.sheets t).k) :
    (p.layout t).inv i = some j ↔ i = (p.sheets t).pick j := by
  have ready := (Bool.and_eq_true_iff.mp (h.work.sides t)).2
  have inv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1).2
  unfold ReadZ.inverse at inv
  exact of_decide_eq_true inv i j

theorem spurious (t : Bool) (i : Fin 26) (j : Fin (p.sheets t).k)
    (hit : (p.layout t).inv i = some j) (bad : i ≠ (p.sheets t).pick j) :
    ¬ Evidence p v C d cc cap ns :=
  fun h => bad ((inverse p v C h t i j).mp hit)

theorem missing (t : Bool) (j : Fin (p.sheets t).k)
    (bad : (p.layout t).inv ((p.sheets t).pick j) = none) :
    ¬ Evidence p v C d cc cap ns := by
  intro h
  have eq := (inverse p v C h t _ j).mpr rfl
  rw [bad] at eq
  contradiction

/-- Nonempty zero columns exercise the actual walk. -/
def zeros (n l : ℕ) : BasisZ.Tables n l :=
  ⟨0,40,0,0,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0⟩

theorem extraZero {n : ℕ} (e : Contour.Site ≃ Fin n) (q : ExactGap.Weights) (l : ℕ) :
    ExtraZ.check e q (zeros n l) 40 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, PayCheck.all_sites.mpr ?_⟩
  intro i
  unfold ExtraZ.siteOK
  apply decide_eq_true
  intro r j
  simp only [zeros,ExtraHostile.zero_walk]
  decide +kernel

def weight : ExactGap.Weights := fun _ => 1

theorem liveScale :
    ExtraZ.check SiteIndex.numbering weight (zeros 16796 1) 40 = true ∧
    ExtraZ.check SiteIndex.numbering weight (zeros 16796 1) 39 = false ∧
    ExtraZ.check SiteIndex.numbering weight (zeros 16796 1) 41 = false :=
  ⟨extraZero _ _ _,ExtraHostile.off_scale _ _ _ rfl⟩

/-- A separate one-site packing fixture avoids computing large words.
Both lengths pass packing, while the same external length accepts only one. -/
theorem packedZero (l : ℕ) :
    BasisZ.check (zeros 1 l) BasisHostile.testColumns = true := by
  refine PayCheck.all_sites.mpr fun _ => PayCheck.all_sites.mpr fun _ => ?_
  have zero : (fun _ : Fin 26 => (0 : ℤ)) = BasisHostile.single 0 := by
    funext j
    simp [BasisHostile.single]
  change (BasisZ.column BasisHostile.testColumns 0 (fun _ => 0)
      (fun _ : Fin 1 => 0) && BasisZ.column BasisHostile.testColumns 0
      (fun _ => 0) (fun _ : Fin 1 => 0)) = true
  rw [zero]
  simp only [BasisZ.column,BasisHostile.field25]
  decide +kernel

theorem padded :
    BasisZ.check (zeros 1 0) BasisHostile.testColumns = true ∧
    BasisZ.check (zeros 1 1) BasisHostile.testColumns = true ∧
    ExtraZ.check SiteIndex.numbering weight (zeros 16796 0) 40 = true ∧
    ExtraZ.check SiteIndex.numbering weight (zeros 16796 1) 40 = true ∧
    widthOK 0 0 = true ∧ widthOK 0 1 = false :=
  ⟨packedZero _,packedZero _,extraZero _ _ _,liveScale.1,rfl,rfl⟩

end GaugeIdentity
