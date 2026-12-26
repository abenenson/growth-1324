import Growth1324.Upper.Prices.VertexPrices

open StanleyWilf RootCut ReturnLaw Scan Signed.Gap.RealGap
open Graph.Binding Graph.Binding.Mask
open Contour (Site Word)
noncomputable section
namespace RootBinding

variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias) (α : ℚ)
    (d : Tables) (O : ℕ → ℕ → Fin n → ℚ) (L : ℕ → Fin n → ℚ) (H : Graph.Word → ℚ)

/-- All word arguments here use the graph convention. A single rational
free supersolution suffices for each nonempty code. -/
structure Payments : Prop where
  unit : H [] = 1
  bang : ∀ i, 1 ≤ L 1 i
  pos : ∀ w ∈ Graph.codes, 0 < H w
  charge : ∀ w ∈ Graph.codes, w ≠ [] → ∀ u, Graph.Legal u → u <+: w →
    ∀ i, entry d O (bits w) i ≤ H w * L (Graph.tag u) i
  free : ∀ w ∈ Graph.codes, w ≠ [] →
    ∃ y, Signed.Super α (G e b) (entry d O (bits w)) y ∧ ∀ i, y i ≤ H w

def height (w : Word) : ℝ := H (bits w)

theorem actOne (r : Signed.Row (Fin n)) :
    Signed.act (fun _ ↦ 1) r = Signed.mass r := by
  induction r with
  | nil => rfl
  | cons x r ih => rw [Signed.act,Signed.mass,ih,mul_one]

variable {α} {d} {O} {L} {H} (ha : 0 < α) (hb : α ≤ 1)
    (q : Payments e b α d O L H)

include ha hb in
theorem freeUnit : value α (G e b) (fun _ ↦ 1) = (fun _ ↦ 1) := by
  have h := freeLaw e b ha hb
  apply Signed.Gap.RealGap.unique h (realEquation h _)
  intro i
  have eq : Signed.step α (G e b) (fun _ ↦ 1) (fun _ ↦ 1) i = 1 := by
    rw [Signed.step,actOne,freeMass,mul_one,mul_one,add_sub_cancel]
  have t := congrArg (fun a : ℚ ↦ (a : ℝ)) eq
  have lift : liftPay (fun _ : Fin n ↦ 1) = (fun _ ↦ 1) := funext fun _ ↦ Rat.cast_one
  change (Signed.step α (G e b) (fun _ ↦ 1) (fun _ ↦ 1) i : ℝ) = ((1 : ℚ) : ℝ) at t
  rw [castStep,lift,Rat.cast_one] at t
  exact t.symm

include q

theorem positive (f : Forest) : 0 < height H (key f) := by
  exact Rat.cast_pos.mpr (q.pos _ (member f))
/-- The rational payments imply the prefix charge bound for the decoded heights, root values and labels. -/
theorem prefixPayment : RootStep.PrefixPay (height H) (D d O) (label L) := by
  intro f u m i
  by_cases hz : bits (key f) = []
  · have h : key f = [] := by rw [← undo (key f),hz]; rfl
    have hu := m.1
    rw [h,List.prefix_nil] at hu
    subst u
    rw [h,bang]
    change D d O (key .nil) i ≤ (H [] : ℝ) * (L 1 i : ℝ)
    rw [empty,q.unit,Rat.cast_one,one_mul]
    exact_mod_cast q.bang i
  have pre : bits u <+: bits (key f) := m.1.map Bool.not
  have s := (Rat.cast_le (K := ℝ)).mpr (q.charge _ (member f) hz _ (legal m) pre i)
  rw [undo,Rat.cast_mul] at s
  rw [label,terminal,ite_eq_right (Graph.tag_pos _).ne']
  exact s

include ha hb
/-- For 0 < α ≤ 1 the rational payments also bound the free continuation by the code height. -/
theorem freePayment : RootStep.FreePay (height H) e b (D d O) α := by
  intro f i
  by_cases hz : bits (key f) = []
  · have h : key f = [] := by rw [← undo (key f),hz]; rfl
    have he : D d O [] = (fun _ ↦ 1) := funext (empty d O)
    rw [height,hz,q.unit,Rat.cast_one,h,he,freeUnit e b ha hb]
  obtain ⟨y,hy,le⟩ := q.free _ (member f) hz
  rw [undo] at hy
  exact rounded (freeLaw e b ha hb) (fun _ ↦ le_rfl) hy id
    (fun _ ↦ H (bits (key f))) le i

omit q in
theorem inductionBound {p : Plan} {strict : Bool} (V : verify d p strict = true)
    (R : Rows e b α d p (terminal L)) (pay : Payments e b α d R.out L H) (f : Forest) :
    (∀ i, survive e b α f 0 i ≤
      RootStep.cost (rate (height H)) f / height H (key f) * D d R.out (key f) i) ∧
    (∀ i, Bounds.prepended e b α f i ≤ RootStep.cost (rate (height H)) f) := by
  have hp := positive e b pay
  exact RootStep.simultaneous _ _ e b ha hb _ _ (ratePos _ hp) hp
    (priceShort _ hp) (priceLong _ hp)
    (shortBlock e b L ha hb V R) (longBlock e b L ha hb V R)
    (prefixPayment e b pay) (freePayment e b ha hb pay) f

omit q in
theorem sourceBound {p : Plan} {strict : Bool} (V : verify d p strict = true)
    (R : Rows e b α d p (terminal L)) (pay : Payments e b α d R.out L H)
    (f : Forest) (i : Fin n) :
    (∑' x : Bounds.Inputs f, (probability e b α (SourceOrder.run x.val) i : ℝ)) ≤
      RootStep.price (rate (height H)) f.mirror := by
  exact (Bounds.sources e b ha hb f i 7 (Or.inr rfl)).2.trans
    (RootStep.outer _ e b ha hb (ratePos _ (positive e b pay))
      (fun t ↦ (inductionBound e b ha hb V R pay t).2) _ (7,i))

end RootBinding
