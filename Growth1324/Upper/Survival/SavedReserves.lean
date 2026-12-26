import Growth1324.Upper.Survival.NestedForests

open StanleyWilf Placement Partition Payment Floor Nested Scan ScanHistory Signed.Gap.RealGap
open Contour (Site)
open Signed (Reserve)
noncomputable section
namespace ReturnLaw

/-- Saved floors are listed from the nearest to the oldest. -/
def restore : Stack → R → R
  | [],x => x
  | y::ys,x => restore ys (join y x)

theorem shift (ys : Stack) (a x : R) :
    restore ys (join a x) = join (restore ys a) x := by
  induction ys generalizing a with
  | nil => rfl
  | cons b bs ih => rw [restore,← associate,ih,restore]

def backs (ys : Stack) : History := List.replicate ys.length .back

variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias) (α : ℚ)

theorem back (K : Reward n) (x y : R) (rs : Stack) (i : Fin n) :
    pay e b α [.back] K (x::y::rs) i = K (join y x::rs) i := by
  simp [pay,probability,move,site]

theorem unwind (K : Reward n) (ys : Stack) (x : R) (rs : Stack) (i : Fin n) :
    pay e b α (backs ys) K (x::(ys ++ rs)) i = K (restore ys x::rs) i := by
  induction ys generalizing x with
  | nil => simp [backs,pay,probability,move,site,restore]
  | cons y ys ih =>
    rw [show backs (y::ys) = [.back] ++ backs ys by simp [backs,List.replicate_succ],
      Payment.bind,List.cons_append,back,ih,restore]

/-- Merge only saved levels whose intervening forests are exhausted.
The current forest still has its original floor. K can read every later level. -/
theorem early {f} (a : Run f) (K : Reward n) (x y : R) (ys rs : Stack) (i : Fin n) :
    pay e b α (a.val ++ backs (y::ys)) K (x::y::(ys ++ rs)) i =
      pay e b α (a.val ++ [.back]) K (x::restore ys y::rs) i := by
  rw [Payment.bind,Payment.bind]
  apply localPay
  intro z j
  rw [back,← shift]
  exact unwind e b α K (y::ys) z rs j

/-- A pure boundary payment can ignore the final reserve. -/
def boundary (X : Fin n → ℝ) : Reward n := fun _ i ↦ X i

theorem discard {f} (a : Run f) (X : Fin n → ℝ) (x : R) (ys rs : Stack) (i : Fin n) :
    pay e b α (a.val ++ backs ys) (boundary X) (x::(ys ++ rs)) i =
      pay e b α a.val (boundary X) [x] i := by
  rw [Payment.bind]
  apply localPay
  intro z j
  rw [unwind]
  rfl

/-- The extra returns are precisely the ones from the original delayed-exit word. -/
theorem delayed {f gs es} (a : Commitment.Arranged f gs es) (hf : f ≠ .nil)
    (X : Fin n → ℝ) (x : R) (ys rs : Stack) (i : Fin n) :
    pay e b α (schedule gs (f.word ys.length)) (boundary X) (x::(ys ++ rs)) i =
      pay e b α es (boundary X) [x] i := by
  obtain ⟨u,p,h⟩ := Commitment.parseSchedule f ys.length (width a _)
  rw [h,fixed p a rfl,Commitment.trailing,ite_eq_right hf]
  exact discard e b α (f := f) ⟨es,gs,a⟩ X x ys rs i

theorem concat (p f : Forest) (K : Reward n) :
    total e b α (p.join f) K = total e b α p (total e b α f K) := by
  induction p with
  | nil => rfl
  | node c d _ ih => rw [Forest.join,total,ih,total]

def lift (X : Reserve n → ℝ) : Reward n := fun s i ↦ X (s.headD 0,i)

def eval (f : Forest) (X : Reserve n → ℝ) (j : Reserve n) :=
  total e b α f (lift X) [j.1] j.2

def survive (f : Forest) (r : R) (i : Fin n) := eval e b α f (fun _ ↦ 1) (r,i)

variable {α} (ha : 0 < α) (hb : α ≤ 1)
include ha hb

theorem earlySum (f : Forest) (K : Reward n) (x y : R) (ys rs : Stack) (i : Fin n) :
    HasSum (fun a : Run f ↦ pay e b α (a.val ++ backs (y::ys)) K (x::y::(ys ++ rs)) i)
      (total e b α f (pay e b α [.back] K) (x::restore ys y::rs) i) := by
  refine (Nested.all e b ha hb f _ _ _).congr_fun ?_
  intro a
  rw [early,Payment.bind]

theorem discardSum (f : Forest) (X : Fin n → ℝ) (x : R) (ys rs : Stack) (i : Fin n) :
    HasSum (fun a : Run f ↦ pay e b α (a.val ++ backs ys) (boundary X) (x::(ys ++ rs)) i)
      (total e b α f (boundary X) [x] i) :=
  (Nested.all e b ha hb f _ _ _).congr_fun fun a ↦ discard e b α a X x ys rs i

theorem top (f : Forest) (K : Reward n) (r : R) (rs : Stack) (i : Fin n) :
    total e b α f K (r::rs) i =
      eval e b α f (fun j ↦ K (j.1::rs) j.2) (r,i) := by
  unfold eval
  apply uniform e b ha hb
  exact fun _ _ ↦ rfl

theorem continueAt (p f : Forest) (X : Reserve n → ℝ) (j : Reserve n) :
    eval e b α (p.join f) X j = eval e b α p (eval e b α f X) j := by
  unfold eval
  rw [concat]
  apply uniform e b ha hb
  exact fun _ _ ↦ rfl

/-- The stop pays for precisely one vertex. The child result is added to
the saved post-gap reserve before processing siblings. -/
theorem node (c d : Forest) (X : Reserve n → ℝ) (j : Reserve n) :
    eval e b α (.node c d) X j =
      value α (B e b) (fun k ↦ eval e b α c
        (fun t ↦ eval e b α d X (join k.1 t.1,t.2)) (0,k.2)) j := by
  rw [eval,total,Nested.gap]
  apply congrArg (fun L ↦ value α (B e b) L j)
  funext k
  rw [eval]
  apply uniform e b ha hb
  intro x i
  rw [back]
  rfl

theorem free (X : Reserve n → ℝ) (i : Fin n) :
    value α (B e b) X (7,i) = value α (G e b) (fun j ↦ X (7,j)) i := by
  refine (reserveSum e b ha hb X 7 i).unique ?_
  refine (freeSum e b ha hb _ i).congr_fun ?_
  intro w
  rw [remainsFree,Option.elim_some]

theorem freeTree (c : Forest) (X : Reserve n → ℝ) (i : Fin n) :
    eval e b α (.node c .nil) X (7,i) =
      value α (G e b) (fun j ↦ eval e b α c (fun t ↦ X (7,t.2)) (0,j)) i := by
  rw [node e b ha hb,free e b ha hb]
  simp only [(absorbs _).1]
  rfl

/-- A leaf terminal is sampled at the site immediately after the root gap. -/
theorem bare (p : Forest) (X : Fin n → ℝ) (j : Reserve n) :
    eval e b α (p.join (.node .nil .nil)) (fun k ↦ X k.2) j =
      eval e b α p (value α (B e b) (fun k ↦ X k.2)) j := by
  rw [continueAt e b ha hb]
  apply congrArg (fun L ↦ eval e b α p L j)
  funext k
  rw [node e b ha hb]
  rfl

/-- Concatenation runs the second forest from the actual terminal state of the first. -/
theorem prefixSum (p f : Forest) (K : Reward n) (s : Stack) (i : Fin n) :
    HasSum (fun a : Run p ↦ pay e b α a.val (total e b α f K) s i)
      (total e b α (p.join f) K s i) := by
  rw [concat]
  exact Nested.all e b ha hb p _ _ _

theorem stackMass (f : Forest) (x : R) (rs : Stack) (i : Fin n) :
    HasSum (fun a : Run f ↦ (Bridge.execute e b α a.val (x::rs) i : ℝ))
      (survive e b α f x i) := by
  have h := Nested.mass e b ha hb f (x::rs) i
  rw [top e b ha hb] at h
  exact h

end ReturnLaw
