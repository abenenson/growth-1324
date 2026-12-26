import Growth1324.Upper.Interleavings.Pieces
import Growth1324.Upper.Gaps.ConsecutiveGaps

open Placement Partition Floor Contour Scan ScanHistory
noncomputable section
namespace Payment

abbrev Stack := List R
abbrev Reward (n : ℕ) := Stack → Fin n → ℝ

def move : History → Stack → Option Stack
  | [],s => some s
  | .emit t :: es,r::rs => (token r t).bind fun x ↦ move es (x::rs)
  | .stop :: es,r::rs => move es (0::r::rs)
  | .back :: es,x::r::rs => move es (join r x::rs)
  | _,_ => none

theorem valid (es : History) (s z : Stack) : move es s = some z ↔ Allowed s es z := by
  induction es generalizing s with
  | nil =>
    constructor
    · intro h; cases Option.some.inj h; exact .nil
    · intro h; cases h; rfl
  | cons ev es ih =>
    cases ev with
    | emit t =>
      cases s with
      | nil => exact ⟨by simp [move],by intro h; cases h⟩
      | cons r rs =>
        rw [move,Option.bind_eq_some_iff]
        constructor
        · rintro ⟨x,h,k⟩; exact .emit h ((ih _).mp k)
        · intro h; cases h with | emit p q => exact ⟨_,p,(ih _).mpr q⟩
    | stop =>
      cases s with
      | nil => exact ⟨by simp [move],by intro h; cases h⟩
      | cons r rs =>
        rw [move,ih]
        exact ⟨fun h ↦ .stop h,by intro h; cases h; assumption⟩
    | back =>
      match s with
      | [] | [_] => exact ⟨by simp [move],by intro h; cases h⟩
      | _::_::_ =>
        rw [move,ih]
        exact ⟨fun h ↦ .back h,by intro h; cases h; assumption⟩

theorem moveAppend (a d : History) (s : Stack) :
    move (a ++ d) s = (move a s).bind (move d) := by
  induction a generalizing s with
  | nil => rfl
  | cons ev es ih =>
    match s with
    | [] | [_] | _::_::_ => cases ev <;> simp [move,ih,Option.bind_assoc]

theorem stoppedStack (w : List ℕ) (r : R) (rs : Stack) :
    move (events w) (r::rs) = (finalFloor w r).map (fun x ↦ 0::x::rs) := by
  induction w generalizing r with
  | nil => rfl
  | cons t w ih =>
    rw [show events (t::w) = .emit t :: events w from rfl,move,finalFloor]
    cases token r t with
    | none => rfl
    | some x => exact ih x

/-- A complete forest can touch its own reserve and no older one.
The same option, including failure, works for every older stack. -/
theorem isolated {f gs es} (p : Commitment.Arranged f gs es) (r : R) :
    ∃ o : Option R, ∀ rs, move es (r::rs) = o.map (· :: rs) := by
  induction p generalizing r with
  | empty => exact ⟨some r,fun _ ↦ rfl⟩
  | @node c d w xs ys a g _ _ ih jh =>
    obtain ⟨u,h⟩ := ih 0
    cases eq : finalFloor w r with
    | none => exact ⟨none,fun rs ↦ by simp [moveAppend,stoppedStack,eq]⟩
    | some x =>
      cases u with
      | none => exact ⟨none,fun rs ↦ by simp [moveAppend,stoppedStack,eq,h]⟩
      | some y =>
        obtain ⟨o,k⟩ := jh (join x y)
        exact ⟨o,fun rs ↦ by simp [moveAppend,stoppedStack,eq,h,move,k]⟩

variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias) (α : ℚ)

def site : History → Fin n → Fin n
  | [],i => i
  | .emit t :: es,i => site es (arrive e i t)
  | _ :: es,i => site es i

theorem siteGap (w : List ℕ) (i : Fin n) : site e (events w) i = finalSite e w i := by
  induction w generalizing i with
  | nil => rfl
  | cons t w ih => exact ih (arrive e i t)

theorem steps (a d : History) (i : Fin n) :
    site e (a ++ d) i = site e d (site e a i) ∧
    probability e b α (a ++ d) i =
      probability e b α a i * probability e b α d (site e a i) := by
  induction a generalizing i with
  | nil => simp [site,probability]
  | cons ev es ih =>
    cases ev <;> simp only [List.cons_append,site,probability,(ih _).1,(ih _).2,mul_assoc,and_self]

def pay (es : History) (K : Reward n) (s : Stack) (i : Fin n) : ℝ :=
  (probability e b α es i : ℝ) * (move es s).elim 0 (fun z ↦ K z (site e es i))

theorem bind (a d : History) (K : Reward n) :
    pay e b α (a ++ d) K = pay e b α a (pay e b α d K) := by
  funext s i
  obtain ⟨h,k⟩ := steps e b α a d i
  simp only [pay,moveAppend,h,k,Rat.cast_mul,mul_assoc]
  cases move a s <;> simp

theorem unit (es : History) (s : Stack) (i : Fin n) :
    pay e b α es (fun _ _ ↦ 1) s i = (Bridge.execute e b α es s i : ℝ) := by
  induction es generalizing s i with
  | nil => simp [pay,probability,move,Bridge.execute]
  | cons ev es ih =>
    have h := bind e b α [ev] es (fun _ _ ↦ 1)
    rw [List.singleton_append] at h
    rw [h]
    unfold pay at ih
    match s with
    | [] => cases ev <;> simp [pay,move,Bridge.execute]
    | r::rs =>
      cases ev with
      | stop => simp [pay,probability,site,move,Bridge.execute,ih]
      | back => cases rs <;> simp [pay,probability,site,move,Bridge.execute,ih]
      | emit t =>
        simp only [pay,move,site,probability,Bridge.execute,reserveWeight,endToken]
        cases token r t <;> simp [ih,arrive]

theorem localPay {f} (x : Run f) (r : R) {K L : Reward n} {rs ts}
    (h : ∀ y j, K (y::rs) j = L (y::ts) j) (i : Fin n) :
    pay e b α x.val K (r::rs) i = pay e b α x.val L (r::ts) i := by
  obtain ⟨o,u⟩ := isolated x.property.choose_spec r
  cases o <;> simp [pay,u,h]

theorem sumPay {A : Type} (a : History) (s : Stack) (i : Fin n)
    {F : A → Reward n} {L : Reward n} (h : ∀ t j, HasSum (fun y ↦ F y t j) (L t j)) :
    HasSum (fun y ↦ pay e b α a (F y) s i) (pay e b α a L s i) := by
  unfold pay
  cases move a s with
  | none => simp
  | some t => exact (h t (site e a i)).mul_left _

variable {α}

theorem absolute (ha : 0 < α) (hb : α ≤ 1) (a : History) (K : Reward n) (s : Stack) (i : Fin n) :
    |pay e b α a K s i| = pay e b α a (fun t j ↦ |K t j|) s i := by
  have h : (0 : ℝ) ≤ probability e b α a i := Rat.cast_nonneg.mpr (Invariant.positive e b ha.le hb a i)
  rw [pay,pay,abs_mul,abs_of_nonneg h]
  cases move a s <;> simp

end Payment
