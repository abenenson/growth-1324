import Growth1324.Upper.Rounding.Dyadic.SlackRow

/-! The exact signed residual and both ordered lifts. -/
noncomputable section
namespace Folded.Order.Arithmetic
open Contour Error Signed

def Accepted {I J D : Type} [Fintype J] [Fintype D] [DecidableEq J]
    (d : Difference J) (H Z : Mat D J) (σ η : Vec J) (M : Kernel I) (Φ : Mat I J)
    (T : Mat J J) (V : Vec I) (Y U : I → ℤ) (X : I → D ⊕ J → ℤ) : Prop :=
  Lift d H σ alpha M Φ T V ∧
    Bounds V Y U X (fun i => mv (W d H η Z) (residual alpha M Φ T i)) M

variable {K D : Type} [Fintype K] [DecidableEq K] [Fintype D] {n m : ℕ}
    {B : Book} {tree : Tree} {b : Scan.Bias} (P : Plan) (e : Site ≃ Fin n)
    (pick : K ↪ Fin 26) (h : check B tree = true) (hf : format B tree = true)
    (hq : ∀ s ∈ order tree, b.q s = (B.q s : ℚ) / 2^30)
    {t w : ℕ} {word : Fin n → ℕ}

include hf hq

theorem slack_tier (idx : Fin m ≃ D ⊕ (Fin 8 × K)) (room : Room8 P B)
    (T : Mat (Fin 8 × K) (Fin 8 × K)) (H Z : Mat D (Fin 8 × K)) (σ η : Vec (Fin 8 × K))
    (guard : Guard σ η) (dim : Fintype.card D + 8 * Fintype.card K ≤ 174)
    (X : Reserve n → D ⊕ (Fin 8 × K) → ℤ)
    (inputs : ∀ k, Inputs8 P e pick h T (W (reserve 8 K) H η Z) k (fun i => X i k))
    (c : Table (Fin 8) (Fin 26)) (rows : Reserve n → BudgetRow)
    (ok : gate8 idx P e B tree t w c X word rows = true) :
    Accepted (reserve 8 K) H Z σ η (Scan.B e b) (slots (features e pick B)) T
      (fun z => potential e B t (c z.1) z.2) (fun z => amount t (rows z))
      (fun z => out8 P h (2*m) z.1 (Scan.init e z.2)) X := by
  have hw := parsed h hf hq
  obtain ⟨up,pass⟩ := rows8 idx P e h ok
  have ce := fun i => (pass i).1
  refine ⟨tier P e pick h hf hq room T H Z σ η _ guard dim X inputs _ ce _ up
    (tested idx P pass), bounds_of idx P pass _ _ (by simpa using dim) ?_ ?_⟩
  · intro i k
    simp only [fold]
    obtain ⟨l,F,hc,hp,hd⟩ := inputs k
    exact reserve_X e b B.q (features e pick B) T _ k (fun j => X j k) hw
      (fun j => mass_bound _ (feature_count pick) (feature_bound e pick h hf j))
      ⟨F,out8 P h l,hp,eight P e h hw room hc,hd⟩ i
  exact lower_slack (Scan.reserveMachine e b) _ _ (fun z => out8 P h (2*m) z.1 z.2)
    (fun z => B.q z.2) (fun z => parsed_weight b B.q hw z.2) ce
    (upper8 P e h hw room up) (fun i => (i.1,Scan.init e i.2)) (fun _ => Scan.combined e b _)

theorem slack_free (idx : Fin m ≃ D ⊕ K) (room : Room1 P B)
    (T : Mat K K) (H Z : Mat D K) (σ η : Vec K)
    (guard : Guard σ η) (dim : Fintype.card D + Fintype.card K ≤ 174)
    (X : Fin n → D ⊕ K → ℤ)
    (inputs : ∀ k, Inputs1 P e pick h T (W free H η Z) k (fun i => X i k))
    (c : Fin 26 → ℤ) (rows : Fin n → BudgetRow)
    (ok : gate1 idx P e B tree t w c X word rows = true) :
    Accepted free H Z σ η (Scan.G e b) (features e pick B) T
      (potential e B t c) (fun i => amount t (rows i))
      (fun i => out1 P h (2*m) (Scan.init e i)) X := by
  have hw := parsed h hf hq
  obtain ⟨up,pass⟩ := rows1 idx P e h ok
  have ce := fun i => (pass i).1
  refine ⟨unshifted P e pick h hf hq room T H Z σ η _ guard dim X inputs _ ce _ up
    (tested idx P pass), bounds_of idx P pass _ _ (by simpa using dim) ?_ ?_⟩
  · intro i k
    simp only [fold]
    obtain ⟨l,F,hc,hp,hd⟩ := inputs k
    exact free_X e b B.q (features e pick B) T _ k (fun j => X j k) hw
      (fun j => mass_bound _ (feature_count pick) (feature_bound e pick h hf j))
      ⟨F,out1 P h l,hp,single P e h hw room hc,hd⟩ i
  exact lower_slack (Scan.freeMachine e b) _ _ (out1 P h (2*m)) B.q
    (parsed_weight b B.q hw) ce (upper1 P e h hw room up) (Scan.init e) (fun _ => stable _)

end Folded.Order.Arithmetic
