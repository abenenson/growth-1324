import Tests.Upper.Receipts.Identity

/-! Exact, separately supplied reserve records. An accepted arithmetic
comparison alone does not identify the signed integers or their scales. -/
namespace GaugePin
open Gauge PayTab

structure Pin (n : ℕ) where
  l : ℕ
  basis : BasisZ.Tables n l

variable {n l : ℕ}

def own (a : BasisZ.Tables n l) : Pin n := ⟨l,a⟩

def same (a b : BasisZ.Tables n l) : Bool :=
  decide (a.σF = b.σF ∧ a.σR = b.σR ∧ a.βX = b.βX ∧ a.βY = b.βY ∧
    (∀ r j k, a.F r j k = b.F r j k) ∧ (∀ r j k, a.R r j k = b.R r j k) ∧
    (∀ r j i, a.X r j i = b.X r j i) ∧ (∀ r j i, a.Y r j i = b.Y r j i))

theorem same_iff (a b : BasisZ.Tables n l) : same a b = true ↔ a = b := by
  cases a
  cases b
  rw [same,decide_eq_true_eq,BasisZ.Tables.mk.injEq]
  simp only [funext_iff]

def check (a : BasisZ.Tables n l) (b : Pin n) : Bool :=
  if e : l = b.l then same (e ▸ a) b.basis else false

theorem exactPin (a : BasisZ.Tables n l) (b : Pin n) : check a b = true ↔ own a = b := by
  obtain ⟨m,b⟩ := b
  by_cases h : l = m
  · subst m
    have eq : check a ⟨l,b⟩ = same a b := dite_eq_left rfl
    rw [eq,same_iff]
    exact ⟨fun e => congrArg own e,fun e => eq_of_heq (Pin.mk.inj e).2⟩
  have eq : check a ⟨m,b⟩ = false := dite_eq_right h
  rw [eq]
  exact ⟨fun e => (Bool.false_ne_true e).elim,fun e => (h (congrArg Pin.l e)).elim⟩

def pad (a : BasisZ.Tables n l) : BasisZ.Tables n (l+1) :=
  ⟨a.σF,a.σR,a.βX,a.βY,
    fun r j => if h : j.val < l then a.F r ⟨j.val,h⟩ else fun _ => 0,
    fun r j => if h : j.val < l then a.R r ⟨j.val,h⟩ else fun _ => 0,
    fun r j => if h : j.val < l then a.X r ⟨j.val,h⟩ else fun _ => 0,
    fun r j => if h : j.val < l then a.Y r ⟨j.val,h⟩ else fun _ => 0⟩

theorem padReject (a : BasisZ.Tables n l) : check (pad a) (own a) = false :=
  dite_eq_right (Nat.succ_ne_self l)

theorem paddedZero (n : ℕ) : pad (GaugeIdentity.zeros n 0) = GaugeIdentity.zeros n 1 := by
  simp [pad,GaugeIdentity.zeros]

def both (p : Packet) (u : Bool → Pin 16796) :=
  decide (∀ t, check (tables p t) (u t) = true)

theorem exactBoth (p : Packet) (u : Bool → Pin 16796) :
    both p u = true ↔ ∀ t, own (tables p t) = u t := by
  rw [both,decide_eq_true_eq]
  exact forall_congr' fun t => exactPin (tables p t) (u t)

theorem widthReject (p : Packet) (u : Bool → Pin 16796) (t : Bool)
    (bad : (p.sheets t).l ≠ (u t).l) : both p u = false := by
  apply Bool.eq_false_of_not_eq_true
  exact fun h => bad (congrArg Pin.l ((exactBoth _ _).mp h t))

def raised (a : BasisZ.Tables n l) : BasisZ.Tables n l :=
  {a with σF := a.σF + 1, σR := a.σR + 1}

def rebias (s : Sheet) : Sheet :=
  {s with basis := {s.basis with βX := s.basis.βX + 1}}

def relay {s : Sheet} (y : Layout s) : Layout (rebias s) :=
  ⟨y.r,y.g,y.a,y.h,y.inv,y.constants,y.words,y.mode⟩

def other (p : Packet) : Packet :=
  {p with sheets := fun t => rebias (p.sheets t)
          layout := fun t => relay (p.layout t)
          values := p.values}

theorem otherNe (p : Packet) : other p ≠ p := by
  intro e
  have eq : (p.sheets true).basis.βX + 1 = (p.sheets true).basis.βX :=
    congrArg (fun z : Packet => (z.sheets true).basis.βX) e
  omega

theorem biasReject (p : Packet) :
    both (other p) (fun t => own (tables p t)) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro ok
  have e := (exactBoth _ _).mp ok true
  have eq : (p.sheets true).basis.βX + 1 = (p.sheets true).basis.βX :=
    congrArg (fun z : Pin 16796 => z.basis.βX) e
  omega

variable (p : Packet) (v : TreeCache (input p)) (C : PayShare.Columns)
  {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}

/-- The remaining substitutions can actually differ. Rebiasing preserves
the projected work packet, not necessarily its packed column checks. -/
theorem distinctPremises (h : Evidence p v C d cc cap ns) :
    ∃ (a : BasisHeader.Data (input p)) (q : Packet), a ≠ tables p ∧ q ≠ p ∧
      BasisHeader.Checked (input p) v C a (fun _ => 40) ∧ Unified.Work (packet q) := by
  refine ⟨fun t => raised (tables p t),other p,?_,otherNe p,?_,h.work⟩
  · intro e
    exact Nat.succ_ne_self _ (congrArg BasisZ.Tables.σF (congrFun e true))
  refine ⟨h.fixed,h.sites,h.packed,fun t => decide_eq_true ?_,h.extra⟩
  change (tables p t).σF + 1 + 40 = (tables p t).σR + 1
  rw [← shift p t (h.work.sides t),Nat.add_right_comm]

theorem consumeDistinct (h : Evidence p v C d cc cap ns) :
    BasisHeader.Checked (input p) v C (tables p) (fun _ => 40) ∧ Unified.Work (packet p) := by
  obtain ⟨a,q,_,_,header,work⟩ := distinctPremises p v C h
  exact GaugeTests.components p q v C a header work h

end GaugePin
