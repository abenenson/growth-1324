module

public import Growth1324.Lower.TreeCoefficients.Endpoint

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open TreeGaps RoundedParents Finset
open scoped Classical
noncomputable section

def Region (m k : ℕ) (A D : Forest) :=
  size A ≤ m-1 ∧ size D ≤ m-1 ∧ size A + size D ≤ k

/-- Local checks on both flags, the two attachment results and the two exceptions. -/
def Allowed (P : Parts) (D : Forest) (i : Rule) :=
  i.out = P ∧ i.dest = D ∧ i ≠ Rule.remOnly P D ∧ i ≠ Rule.childOnly (P.1 ++ P.2) D

theorem Allowed.mem {P : Parts} {D : Forest} {i : Rule} (h : Allowed P D i) :
    i ∈ Rule.residual P D :=
  mem_erase.mpr ⟨h.2.2.2,mem_erase.mpr ⟨h.2.2.1, Rule.mem_rules.mpr ⟨h.1,h.2.1⟩⟩⟩

theorem Region.closed {m k e : ℕ} {A D : Forest} {i : Rule}
    (h : Region m k A D) (ok : Allowed (cut A e) D i) :
    Region m k i.A i.D ∧ Region m k (i.P.1 ++ i.P.2) i.R ∧
    size i.A + size i.D < size A + size D ∧ deg i.P i.R < size A + size D := by
  have hs := Rule.smaller ok.mem
  rw [deg, recover] at hs
  unfold Region at *
  unfold deg at *
  omega

/-- Only the values named by a finite derivation are read. -/
structure Grid where
  c : ℚ
  z : Forest → Forest → ℚ
  v : Parts → Forest → ℚ

namespace Grid
variable (g : Grid) (r : ℚ)

def b (s : Finset Rule) : ℚ :=
  ∑ i ∈ s, r^2 * (g.z i.A i.D * g.v i.P i.R)

def Accurate (A D : Forest) :=
  (0 ≤ (g.z A D : ℝ) ∧ (g.z A D : ℝ) ≤ Z r A D) ∧
  ∀ P : Parts, P.1 ++ P.2 = A → 0 ≤ (g.v P D : ℝ) ∧ (g.v P D : ℝ) ≤ E r P D

/-- Proofs for smaller entries can be shared by all rows that use them.
The finite set at each prefix prevents counting a split twice. -/
inductive Certified (m k : ℕ) : Forest → Forest → Prop
  | empty (hz : g.z [] [] = g.c) (he : g.v ([],[]) [] = g.c) : Certified m k [] []
  | step {A D : Forest} (s : ℕ → Finset Rule)
      (region : Region m k A D) (pos : 0 < size A + size D)
      (ok : ∀ e ≤ A.length, ∀ i ∈ s e, Allowed (cut A e) D i)
      (left : ∀ e ≤ A.length, ∀ i ∈ s e, Certified m k i.A i.D)
      (right : ∀ e ≤ A.length, ∀ i ∈ s e, Certified m k (i.P.1 ++ i.P.2) i.R)
      (hz : divCheck (∑ e ∈ range (A.length+1), g.b r (s e))
        (1 - 2 * r^2 * g.c) (g.z A D) = true)
      (he : ∀ e ≤ A.length, divCheck (g.b r (s e) +
        (if e = A.length then r^2 * g.c * g.z A D else 0))
        (1 - r^2 * g.c) (g.v (cut A e) D) = true) : Certified m k A D

theorem lower_b {A D : Forest} {e : ℕ} {s : Finset Rule}
    (ok : ∀ i ∈ s, Allowed (cut A e) D i)
    (left : ∀ i ∈ s, g.Accurate r i.A i.D)
    (right : ∀ i ∈ s, g.Accurate r (i.P.1 ++ i.P.2) i.R) :
    0 ≤ (g.b r s : ℝ) ∧ (g.b r s : ℝ) ≤ B r A D e := by
  have sub : s ⊆ Rule.residual (cut A e) D := fun i hi => (ok i hi).mem
  have hb : (g.b r s : ℝ) =
      ∑ i ∈ s, (r : ℝ)^2 * ((g.z i.A i.D : ℝ) * (g.v i.P i.R : ℝ)) := by
    unfold b
    refine (map_sum (Rat.castHom ℝ) (fun i : Rule => r^2 * (g.z i.A i.D * g.v i.P i.R)) s).trans ?_
    exact sum_congr rfl fun i _ => by simp
  rw [hb]
  exact lower_products (A := fun i => Z r i.A i.D) (B := fun i => E r i.P i.R)
    sub (sq_nonneg _) (fun i hi => (left i hi).1)
    (fun i hi => (right i hi).2 _ rfl)
    (fun _ _ _ => mul_nonneg (tsum_nonneg (term_nn _ _)) (tsum_nonneg (term_nn _ _)))

end Grid
end
end Growth1324.Lower.TreeCoefficients
