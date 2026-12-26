import Growth1324.Upper.Rounding.Order.SignedLiterals

/-! Clients for an arbitrary tier and its unshifted analogue.
All output words belong to the same traversal for the chosen plan. -/
noncomputable section
namespace Folded.Order
open Contour Error Signed

variable {n : ℕ} {B : Book} {tree : Tree} {b : Scan.Bias}
    {K L D : Type} [Fintype K] (P : Plan) (e : Site ≃ Fin n) (pick : K ↪ Fin 26)
    (h : check B tree = true) (hf : format B tree = true)
    (hq : ∀ s ∈ order tree, b.q s = (B.q s : ℚ) / 2^30)

def Inputs8 (T : Mat (Fin 8 × K) (Fin 8 × K)) (U : Mat L (Fin 8 × K))
    (k : L) (x : Reserve n → ℤ) : Prop :=
  ∃ (l : ℕ) (F : Reserve n → ℤ),
    channel8 P e B tree l .nearest F = true ∧
    (∀ z, Product (features e pick B z.2) (fun j => projected T U (z.1,j) k) (F z)) ∧
    ∀ r i, Direct (features e pick B i) (fun j => U k (r,j))
      (fun j => projected T U (r,j) k) (out8 P h l r (Scan.init e i)) (x (r,i))

def Inputs1 (T : Mat K K) (U : Mat L K) (k : L) (x : Fin n → ℤ) : Prop :=
  ∃ (l : ℕ) (F : Fin n → ℤ),
    channel1 P e B tree l .nearest F = true ∧
    (∀ i, Product (features e pick B i) (tr (projected T U) k) (F i)) ∧
    ∀ i, Direct (features e pick B i) (U k) (tr (projected T U) k)
      (out1 P h l (Scan.init e i)) (x i)

variable [DecidableEq K] [Fintype D]
include hf hq
/-- The ordered reserve checks, field inputs and ceiling data yield the residual inequality under the guard and dimension bound. -/
theorem tier (room : Room8 P B) (T : Mat (Fin 8 × K) (Fin 8 × K))
    (H Z : Mat D (Fin 8 × K)) (σ η : Vec (Fin 8 × K)) (V : Vec (Reserve n))
    (guard : Guard σ η) (dim : Fintype.card D + 8 * Fintype.card K ≤ 174)
    (X : Reserve n → D ⊕ (Fin 8 × K) → ℤ)
    (inputs : ∀ k, Inputs8 P e pick h T (W (reserve 8 K) H η Z) k (fun i => X i k))
    (Y : Reserve n → ℤ) (ce : ∀ i, Ceiling (V i) (Y i)) (v : ℕ)
    (up : channel8 P e B tree v .up Y = true)
    (test : ∀ i, Test (X i) (rawSlack (Y i) (out8 P h v i.1 (Scan.init e i.2)))) :
    Lift (reserve 8 K) H σ alpha (Scan.B e b) (slots (features e pick B)) T V := by
  have hw := parsed h hf hq
  refine reserve_lift_local e b B.q (features e pick B) hw (feature_count pick)
    (feature_bound e pick h hf) T H Z σ η V guard dim X ?_ Y
    (fun z => out8 P h v z.1 z.2) ce (upper8 P e h hw room up) test
  intro k
  obtain ⟨l,F,hc,hp,hd⟩ := inputs k
  exact ⟨F,out8 P h l,hp,eight P e h hw room hc,hd⟩
/-- The corresponding checks for one block yield the free residual inequality under the guard and dimension bound. -/
theorem unshifted (room : Room1 P B) (T : Mat K K)
    (H Z : Mat D K) (σ η : Vec K) (V : Vec (Fin n))
    (guard : Guard σ η) (dim : Fintype.card D + Fintype.card K ≤ 174)
    (X : Fin n → D ⊕ K → ℤ)
    (inputs : ∀ k, Inputs1 P e pick h T (W free H η Z) k (fun i => X i k))
    (Y : Fin n → ℤ) (ce : ∀ i, Ceiling (V i) (Y i)) (v : ℕ)
    (up : channel1 P e B tree v .up Y = true)
    (test : ∀ i, Test (X i) (rawSlack (Y i) (out1 P h v (Scan.init e i)))) :
    Lift free H σ alpha (Scan.G e b) (features e pick B) T V := by
  have hw := parsed h hf hq
  refine free_lift_local e b B.q (features e pick B) hw (feature_count pick)
    (feature_bound e pick h hf) T H Z σ η V guard dim X ?_ Y
    (out1 P h v) ce (upper1 P e h hw room up) test
  intro k
  obtain ⟨l,F,hc,hp,hd⟩ := inputs k
  exact ⟨F,out1 P h l,hp,single P e h hw room hc,hd⟩

end Folded.Order
