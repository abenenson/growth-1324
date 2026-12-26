import Growth1324.Upper.Survival.SavedReserves

open StanleyWilf Placement Partition Payment Floor Nested Scan ScanHistory Signed.Gap.RealGap ReturnLaw
open Contour (Site)
open Signed (Reserve)
noncomputable section
namespace Bounds

variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias) {α : ℚ} (ha : 0 < α) (hb : α ≤ 1)

abbrev Inputs (f : Forest) := {s : SourceOrder.Source // s.first = f}

def embed (f : Forest) : Inputs f ↪ Run f.mirror where
  toFun x := ⟨SourceOrder.run x.val, by
    rw [← congrArg Forest.mirror x.property]
    exact ⟨_,Commitment.arranged x.val.order⟩⟩
  inj' := fun _ _ h ↦ Subtype.ext (SourceOrder.injective (congrArg Subtype.val h))

include ha hb

theorem positive (f : Forest) (r : R) (i : Fin n) : 0 ≤ survive e b α f r i := by
  apply HasSum.nonneg _ (Nested.all e b ha hb f (lift (fun _ ↦ 1)) [r] i)
  intro x
  have h : (0 : ℝ) ≤ probability e b α x.val i :=
    Rat.cast_nonneg.mpr (Invariant.positive e b ha.le hb _ _)
  unfold pay
  cases move x.val [r] <;> simp [lift,h]

/-- For 0 < α ≤ 1 and initial reserve 0 or 7, sum over all ordered, Four-avoiding sources at a fixed input without a size cutoff. -/
theorem sources (f : Forest) (i : Fin n) (r : R) (hr : r = 0 ∨ r = 7) :
    Summable (fun x : Inputs f ↦ (probability e b α (SourceOrder.run x.val) i : ℝ)) ∧
    (∑' x : Inputs f, (probability e b α (SourceOrder.run x.val) i : ℝ)) ≤
      survive e b α f.mirror r i := by
  have h := stackMass e b ha hb f.mirror r [] i
  have eq (x : Inputs f) : (probability e b α (SourceOrder.run x.val) i : ℝ) =
      (Bridge.execute e b α (embed f x).val [r] i : ℝ) := by
    obtain ⟨u,v⟩ := Survival.payment (SourceOrder.legal x.val) e b α i
    rcases hr with rfl | rfl
    · exact congrArg Rat.cast u.symm
    exact congrArg Rat.cast v.symm
  have s : Summable (fun x : Inputs f ↦ (probability e b α (SourceOrder.run x.val) i : ℝ)) :=
    (h.summable.comp_injective (embed f).injective).congr (fun x ↦ (eq x).symm)
  refine ⟨s,hasSum_le_inj _ (embed f).injective ?_ (fun x ↦ (eq x).le) s.hasSum h⟩
  intro a _
  rw [← Payment.unit]
  have p : (0 : ℝ) ≤ probability e b α a.val i :=
    Rat.cast_nonneg.mpr (Invariant.positive e b ha.le hb _ _)
  unfold pay
  cases move a.val [r] <;> simp [p]

/-- A fixed family permits pointwise ordered signed terminals, including
a scalar already accounted for in the comparison premise. -/
theorem through (f : Forest) {X Y : Reserve n → ℝ} {C : ℝ}
    (h : ∀ j, X j ≤ C * Y j) (j : Reserve n) :
    eval e b α f X j ≤ C * eval e b α f Y j := by
  refine hasSum_le ?_ (Nested.all e b ha hb f (lift X) [j.1] j.2)
    ((Nested.all e b ha hb f (lift Y) [j.1] j.2).mul_left C)
  intro a
  have p : (0 : ℝ) ≤ probability e b α a.val j.2 :=
    Rat.cast_nonneg.mpr (Invariant.positive e b ha.le hb _ _)
  unfold pay
  rw [mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ p
  cases move a.val [j.1] with
  | none => simp
  | some t => exact h (t.headD 0,site e a.val j.2)

theorem throughGap {X Y : Reserve n → ℝ} {C : ℝ} (h : ∀ j, X j ≤ C * Y j)
    (j : Reserve n) : value α (B e b) X j ≤ C * value α (B e b) Y j := by
  refine hasSum_le ?_ (reserveSum e b ha hb X j.1 j.2)
    ((reserveSum e b ha hb Y j.1 j.2).mul_left C)
  intro w
  have p : (0 : ℝ) ≤ probability e b α (events w) j.2 :=
    Rat.cast_nonneg.mpr (Invariant.positive e b ha.le hb _ _)
  rw [mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ p
  cases finalFloor w j.1 with
  | none => simp
  | some x => exact h (x,finalSite e w j.2)

/-- A free gap adds histories. Its dominating reward must also pay
nonnegatively on the added histories. -/
theorem release {X : Reserve n → ℝ} {Y : Fin n → ℝ}
    (pos : ∀ i, 0 ≤ Y i) (h : ∀ j, X j ≤ Y j.2) (j : Reserve n) :
    value α (B e b) X j ≤ value α (G e b) Y j.2 := by
  refine hasSum_le ?_ (reserveSum e b ha hb X j.1 j.2) (freeSum e b ha hb Y j.2)
  intro w
  apply mul_le_mul_of_nonneg_left _ (Rat.cast_nonneg.mpr (Invariant.positive e b ha.le hb _ _))
  cases finalFloor w j.1 with
  | none => exact pos _
  | some x => exact h (x,finalSite e w j.2)

def prepended (α : ℚ) (f : Forest) :=
  value α (G e b) (survive e b α f 0)

theorem prepend {f : Forest} {D : Fin n → ℝ} {C : ℝ}
    (h : ∀ i, survive e b α f 0 i ≤ C * D i) (i : Fin n) :
    prepended e b α f i ≤ C * value α (G e b) D i := by
  refine hasSum_le ?_ (freeSum e b ha hb _ i) ((freeSum e b ha hb D i).mul_left C)
  intro w
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h _)
    (Rat.cast_nonneg.mpr (Invariant.positive e b ha.le hb _ _))

theorem later (c d : Forest) {T : ℝ} (ht : 0 ≤ T)
    (tail : ∀ j : Reserve n, survive e b α d j.1 j.2 ≤ T) (j : Reserve n) :
    survive e b α (.node c d) j.1 j.2 ≤ T * prepended e b α c j.2 := by
  unfold survive
  rw [node e b ha hb]
  refine le_trans (release e b ha hb (Y := fun i ↦ T * survive e b α c 0 i)
    (fun i ↦ mul_nonneg ht (positive e b ha hb c 0 i)) ?_ _) ?_
  · intro k
    apply through e b ha hb
    intro x
    rw [mul_one]
    exact tail (join k.1 x.1,x.2)
  refine hasSum_le ?_ (freeSum e b ha hb _ j.2) ((freeSum e b ha hb _ j.2).mul_left T)
  intro w
  exact (mul_left_comm _ T _).le

/-- The actual crossing children and later siblings can be replaced by
a bare leaf and a boundary reward once their two smaller bounds are supplied. -/
theorem crossing (p c d : Forest) {T U : ℝ} (ht : 0 ≤ T) (X : Fin n → ℝ)
    (tail : ∀ j : Reserve n, survive e b α d j.1 j.2 ≤ T)
    (child : ∀ i, survive e b α c 0 i ≤ U * X i) (j : Reserve n) :
    survive e b α (p.join (.node c d)) j.1 j.2 ≤
      (T * U) * eval e b α (p.join (.node .nil .nil)) (fun k ↦ X k.2) j := by
  rw [bare e b ha hb]
  unfold survive
  rw [continueAt e b ha hb]
  apply through e b ha hb
  intro k
  rw [node e b ha hb]
  apply throughGap e b ha hb
  intro z
  refine (through e b ha hb c (Y := fun _ ↦ 1) (C := T) ?_ (0,z.2)).trans ?_
  · intro x
    rw [mul_one]
    exact tail (join z.1 x.1,x.2)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (child z.2) ht

theorem freeIdentity (f : Forest) (i : Fin n) :
    survive e b α (.node f .nil) 7 i = prepended e b α f i :=
  freeTree e b ha hb f (fun _ ↦ 1) i

end Bounds
