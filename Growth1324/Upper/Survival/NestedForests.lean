import Growth1324.Upper.Survival.ForestPayment

open Placement Partition Payment Floor StanleyWilf Scan ScanHistory Signed.Gap.RealGap
open Contour (Site)
noncomputable section
namespace Nested

variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias) (α : ℚ)

def Sums {A : Type} (u : A → History) (F : Reward n → Reward n) :=
  ∀ K s i, HasSum (fun a ↦ pay e b α (u a) K s i) (F K s i)

def gap (K : Reward n) : Reward n
  | [],_ => 0
  | r::rs,i => value α (B e b) (fun j ↦ K (0::j.1::rs) j.2) (r,i)

def total : Forest → Reward n → Reward n
  | .nil,K => K
  | .node c d,K => gap e b α (total c (pay e b α [.back] (total d K)))

variable {α} (ha : 0 < α) (hb : α ≤ 1)
include ha hb

theorem gapSum : Sums e b α events (gap e b α) := by
  intro K s i
  cases s with
  | nil =>
    have h (w : List ℕ) : move (events w) [] = none := by cases w <;> rfl
    simp [pay,h,gap]
  | cons r rs =>
    refine (reserveSum e b ha hb (fun j ↦ K (0::j.1::rs) j.2) r i).congr_fun ?_
    intro w
    rw [pay,stoppedStack,siteGap]
    cases finalFloor w r <;> rfl

/-- The absolute payment is summed through both families before flattening. -/
theorem product {A C : Type} {u : A → History} {v : C → History}
    {F G : Reward n → Reward n} (hu : Sums e b α u F) (hv : Sums e b α v G) :
    Sums e b α (fun p : A × C ↦ u p.1 ++ v p.2) (fun K ↦ F (G K)) := by
  intro K s i
  have inner (L : Reward n) (a : A) :
      HasSum (fun c ↦ pay e b α (u a ++ v c) L s i) (pay e b α (u a) (G L) s i) := by
    simp only [Payment.bind]
    exact sumPay e b α (u a) s i (F := fun c ↦ pay e b α (v c) L) (hv L)
  let M : Reward n := fun t j ↦ |K t j|
  refine GapHistory.flatten (Equiv.sigmaEquivProd A C) _
    (g := fun a ↦ pay e b α (u a) (G K) s i)
    (u := fun a ↦ pay e b α (u a) (G M) s i)
    (inner K) ?_ (hu (G M) s i).summable (hu (G K) s i)
  exact fun a ↦ (inner M a).congr_fun fun c ↦ Payment.absolute e b ha hb _ K s i

omit ha hb in
theorem follow {C : Type} {u : C → History} {F : Reward n → Reward n}
    (h : Sums e b α u F) (a : History) :
    Sums e b α (fun c ↦ a ++ u c) (fun K ↦ pay e b α a (F K)) := by
  intro K s i
  simp only [Payment.bind]
  exact sumPay e b α a s i (F := fun c ↦ pay e b α (u c) K) (h K)

/-- One summand per distinct event list, including all killed and zero weight lists. -/
theorem all (f : Forest) : Sums e b α (fun x : Run f ↦ x.val) (total e b α f) := by
  induction f with
  | nil =>
    intro K s i
    have h : HasSum (fun x : Run .nil ↦ pay e b α x.val K s i) (pay e b α blank.val K s i) := by
      apply hasSum_single
      intro x hx
      exact (hx (Subtype.ext (Commitment.empty x.property.choose_spec))).elim
    simpa [pay,blank,move,site,probability,total] using h
  | node c d ic id =>
    have tail := product e b ha hb ic (follow e b id [.back])
    have full := product e b ha hb (gapSum e b ha hb) tail
    intro K s i
    apply (Partition.split c d).hasSum_iff.mp
    refine (full K s i).congr_fun ?_
    rintro ⟨w,x,y⟩
    change pay e b α (events w ++ x.val ++ .back :: y.val) K s i =
      pay e b α (events w ++ (x.val ++ .back :: y.val)) K s i
    rw [List.append_assoc]

theorem absoluteSum (f : Forest) (K : Reward n) (s : Stack) (i : Fin n) :
    HasSum (fun x : Run f ↦ |pay e b α x.val K s i|)
      (total e b α f (fun t j ↦ |K t j|) s i) :=
  (all e b ha hb f _ s i).congr_fun fun x ↦ Payment.absolute e b ha hb x.val K s i

theorem regroup (f : Forest) (K : Reward n) (s : Stack) (i : Fin n)
    {J : Type} (tag : Run f → J) :
    HasSum (fun j ↦ ∑' x : tag ⁻¹' {j}, pay e b α x.val.val K s i)
      (total e b α f K s i) :=
  (all e b ha hb f K s i).tsum_fiberwise tag

theorem mass (f : Forest) (s : Stack) (i : Fin n) :
    HasSum (fun x : Run f ↦ (Bridge.execute e b α x.val s i : ℝ))
      (total e b α f (fun _ _ ↦ 1) s i) :=
  (all e b ha hb f _ s i).congr_fun fun x ↦ (Payment.unit e b α x.val s i).symm

theorem uniform (f : Forest) (r : R) {K L : Reward n} {rs ts}
    (h : ∀ y j, K (y::rs) j = L (y::ts) j) (i : Fin n) :
    total e b α f K (r::rs) i = total e b α f L (r::ts) i := by
  refine (all e b ha hb f K (r::rs) i).unique ?_
  exact (all e b ha hb f L (r::ts) i).congr_fun fun x ↦ localPay e b α x r h i

end Nested
