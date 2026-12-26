import Growth1324.Upper.Prices.SignedSum

open Contour StanleyWilf RootCut
noncomputable section
namespace Charge

def expire (s : Stack) := s.getLast?.bind fun w =>
  if size w = 9 then some (w ++ [true]) else none

def due (s : Stack) (b : Bool) := if b then expire s else s.head?

def charges (s : Stack) : Word → List Word
  | [] => []
  | b::w => (due s b).toList ++ charges (ForestScan.move s b) w

def children : Forest → List Word
  | .nil => []
  | .node c d => c.path :: (children c ++ children d)

theorem grammar (f : Forest) : ForestScan.Forest f.path (children f) := by
  induction f with
  | nil => exact .empty
  | node _ _ a b => exact .tree a b

def hit (u w : Word) : ℕ := if w = u then 1 else 0

theorem opening {s : Stack} (r : Reach s) (P : Word → ℕ) :
    (expire s = none ∧ O s = push s ∧ Ledger.onOpen P s = 0) ∨
    ∃ a w, s = a ++ [w] ∧ size w = 9 ∧ expire s = some (w ++ [true]) ∧
      O s = push a ∧ Ledger.onOpen P s = P (w ++ [true]) := by
  have pw : s.Pairwise Sites.Younger := by
    obtain ⟨u,h,_,rfl⟩ := Sites.represent r
    exact h.1.filter _
  by_cases e : ∃ a w, s = a ++ [w] ∧ size w = 9
  · obtain ⟨a,w,rfl,h⟩ := e
    have t := Ledger.expiration P pw h
    exact .inr ⟨a,w,rfl,h,by simp [expire,h],t.2,t.1⟩
  rcases Ledger.openCases P r with ⟨x,y⟩ | ⟨a,w,z,h,_⟩
  · refine .inl ⟨?_,y,x⟩
    unfold expire
    cases l : s.getLast? with
    | none => rfl
    | some w =>
      obtain ⟨a,z⟩ := List.getLast?_eq_some_iff.mp l
      have ne : size w ≠ 9 := fun h => e ⟨a,w,z,h⟩
      simp [ne]
  exact (e ⟨a,w,z,h⟩).elim

theorem step {s : Stack} (r : Reach s) (b : Bool) : Reach (ForestScan.move s b) := by
  cases b
  · exact .down r
  exact .up r

theorem counts {s : Stack} (r : Reach s) (u w : Word) :
    (charges s w).count u = ForestScan.bill (hit u) s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    rw [charges,List.count_append,ih (step r b),ForestScan.bill]
    apply congrArg (· + _)
    cases b with
    | false => cases s <;> simp [due,Ledger.onClose,List.count_cons,hit]
    | true =>
      rcases opening r (hit u) with ⟨a,_,d⟩ | ⟨_,_,_,_,a,_,d⟩ <;>
        simp [due,a,d,List.count_cons,hit]

theorem total (u : Word) (l : List Word) :
    (l.map Ledger.code).count u = (l.map (fun w => hit u (Ledger.code w))).sum := by
  induction l with
  | nil => rfl
  | cons w l ih => simp [List.count_cons,ih,hit,add_comm]

theorem paidOnce (f : Forest) :
    ForestScan.finalStack [] f.path = [] ∧
    (charges [] f.path).Perm ((children f).map Ledger.code) := by
  refine ⟨(ForestScan.once (fun _ => 0) (grammar f)).1,List.perm_iff_count.mpr ?_⟩
  intro u
  rw [counts .nil,total,(ForestScan.once (hit u) (grammar f)).2]

variable (v : Word → ℝ)

def toll (s : Stack) (b : Bool) := ((due s b).toList.map v).prod

theorem priceList (f : Forest) :
    (((children f).map Ledger.code).map v).prod = RootStep.price v f := by
  induction f with
  | nil => rfl
  | node c d i j =>
    rw [children,List.map_cons,List.map_append,List.map_cons,List.map_append,
      List.prod_cons,List.prod_append,i,j,RootStep.price,mul_assoc]
    rfl

theorem conservation (f : Forest) :
    ((charges [] f.path).map v).prod = RootStep.price v f := by
  exact ((paidOnce f).2.map v).prod_eq.trans (priceList v f)

theorem expired {w : Word} {s : Stack} (g : Sites.Good (w::s)) (h : 10 ≤ size w) :
    keep (w::s) = [] ∧ C (keep (w::s)) = [] ∧ toll v (keep (w::s)) false = 1 ∧
      ∀ b, Ledger.code (w ++ [b]) = Ledger.code w := by
  have z : keep (w::s) = [] := by
    rw [show keep (w::s) = keep s by simp [keep,Nat.not_lt.mpr h],
      Sites.noYoung g.1 (Nat.not_lt.mpr h)]
  rw [z]
  exact ⟨rfl,rfl,rfl,Ledger.frozen h⟩

end Charge
