import Growth1324.Upper.Check.SiteWalk.SiteLoop
import Growth1324.Upper.Check.Basis.BasisTest
import Growth1324.Upper.Check.Basis.ReserveWalk

namespace ExtraZ
open ExactGap Signed Contour Assembly ExtraWalk

def entry (δ : ℕ) (X Y acc : ℤ) : Bool :=
  decide (A * Q^10 * (X * 2^δ) + (Q-A) * acc ≤ Q * Q^10 * Y)

theorem clear (S d : ℚ) (hs : 0 < S) (hd : 0 < d) (X Y acc : ℤ) :
    ((A : ℚ) * (Q : ℚ)^10 * (X * d) + ((Q : ℚ)-A) * acc ≤ (Q : ℚ) * (Q : ℚ)^10 * Y) ↔
    alpha * ((X : ℚ) / S) + (1 - alpha) * ((acc : ℚ) / ((Q : ℚ)^10 * (S*d)))
      ≤ (Y : ℚ) / (S*d) := by
  have hq := posQ
  have hp : 0 < (Q : ℚ) * (Q : ℚ)^10 * (S*d) := by positivity
  rw [← mul_le_mul_iff_left₀ hp (b := alpha * ((X : ℚ) / S) + _) (c := (Y : ℚ) / (S*d))]
  unfold alpha
  apply iff_of_eq
  congr 1 <;> field_simp

theorem entry_iff {σF σR δ : ℕ} (hδ : σF + δ = σR) (X Y acc : ℤ) :
    entry δ X Y acc = true ↔
    alpha * ((X : ℚ) / 2^(40+σF)) + (1 - alpha) * ((acc : ℚ) / ((Q : ℚ)^10 * 2^(40+σR)))
      ≤ (Y : ℚ) / 2^(40+σR) := by
  rw [entry,decide_eq_true_eq,← Int.cast_le (R := ℚ),← hδ,← Nat.add_assoc,pow_add _ (40+σF)]
  push_cast
  exact clear _ _ (by positivity) (by positivity) X Y acc

variable {n l : ℕ} (e : Site ≃ Fin n) (q : Weights) (T : BasisZ.Tables n l)

def siteOK (δ : ℕ) (i : Fin n) :=
  decide (∀ r : Floor.R, ∀ j : Fin l,
    entry δ (T.X r j i) (T.Y r j i)
      (accumR e q (fun w => T.Y w.1 j w.2) 10 (r,Scan.init e i)) = true)

def check (δ : ℕ) :=
  decide (T.σF + δ = T.σR) && PayCheck.every (siteOK e q T δ)

theorem windows (δ : ℕ) :
    (∀ a, a < 5 → Sharded.window (siteOK e q T δ) a = true) ↔
      PayCheck.every (siteOK e q T δ) = true := by
  apply Sharded.windows_iff
  intro a
  rw [SiteIndex.exactWidth e]
  unfold Graph.Binding.Mask.start
  omega

variable (D : Tier n) (a : BasisZ.Tables n D.l)

theorem extra_iff {δ : ℕ} (hb : BasisZ.Binds D a) (hδ : a.σF + δ = a.σR) :
    PayCheck.every (siteOK e q a δ) = true ↔ extraOK e q D = true := by
  have hs : (0 : ℚ) < 2^(40+a.σR) := by positivity
  rw [PayCheck.all_sites,extraOK,BoundaryParts.column_iff]
  simp only [siteOK,decide_eq_true_eq,Prod.forall,step,Scan.B,
    accumR_eq e q _ _ hs,hb.1,hb.2]
  exact ⟨fun h r i j => (entry_iff hδ _ _ _).mp (h i r j),
         fun h i r j => (entry_iff hδ _ _ _).mpr (h r i j)⟩

theorem check_iff (δ : ℕ) (hb : BasisZ.Binds D a) :
    check e q a δ = true ↔ a.σF + δ = a.σR ∧ extraOK e q D = true := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right fun h => extra_iff e q D a hb h

theorem extra_of_check (δ : ℕ) (hb : BasisZ.Binds D a)
    (h : check e q a δ = true) : extraOK e q D = true :=
  ((check_iff e q D a δ hb).mp h).2

theorem aligned {f r a scale : ℕ} (hf : f+a = scale) (hr : r+a = 40+scale) :
    f+40 = r := by omega

end ExtraZ
