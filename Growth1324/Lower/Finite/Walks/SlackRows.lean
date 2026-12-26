module

public import Growth1324.Lower.Check.SiteTables
public import Growth1324.Lower.Finite.Prices.Packing.SharedPages

/-! # Slacks at depths one to four from the two columns at depth zero

For `q > 0`, one rounded-down quotient gives the largest integer `s'` with `(unit16+s')*q ≤ C.a*unit16+C.b*s`.
Repeating this from depth zero gives the other four depths, so `ChainLaw` needs no test of its payments.

The floor row of a label is a stored one where a row is given and the smaller of its two slacks
elsewhere. Rows have to be given only at labels that others promote to, since the smaller slack need not
fall under promotion there. Nothing here assumes which labels those are.

These facts stay as tests: nonempty labels have nonnegative slacks, a stored row is nonnegative at depth zero and
below both slacks, and the floor row falls under promotion. A negative slack is never replaced by zero. -/
@[expose] public section
namespace Domino.Motif.Bind.Rule
open Finset Forest

variable {m : Menu} {R : RateTable} {S : FloorTable} {C : ChainTable}

/-! ## One payment -/

/-- One quotient, rounded down. The generator of the tables takes the same step. -/
def nextSlack (C : ChainTable) (q s : ℤ) : ℤ := (C.a*unit16+C.b*s)/q-unit16

theorem next_pays {q : ℤ} (hq : 0 < q) (s : ℤ) :
    (unit16+nextSlack C q s)*q ≤ C.a*unit16+C.b*s := by
  rw [nextSlack,add_sub_cancel]
  exact Int.ediv_mul_le _ hq.ne'

/-- No larger slack can be paid, so one step more is always refused. -/
theorem next_greatest {q s s' : ℤ} (hq : 0 < q) (h : (unit16+s')*q ≤ C.a*unit16+C.b*s) :
    s' ≤ nextSlack C q s := by
  have e := (Int.le_ediv_iff_mul_le hq).mpr h
  unfold nextSlack
  omega

theorem next_mono {q s t : ℤ} (hq : 0 < q) (hb : 0 ≤ C.b) (h : s ≤ t) :
    nextSlack C q s ≤ nextSlack C q t :=
  next_greatest hq ((next_pays hq s).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hb)))

def fill (C : ChainTable) (q : ℕ → ℤ) (s : ℤ) : ℕ → ℤ
  | 0 => s
  | d+1 => nextSlack C (q (d+1)) (fill C q s d)

/-- Among all rows that start no higher and meet every payment, the rule gives the greatest. -/
theorem fill_greatest {q u : ℕ → ℤ} {s : ℤ} (hb : 0 ≤ C.b) (hq : ∀ d ∈ range 5, 0 < q d) (start : u 0 ≤ s)
    (pay : ∀ d ∈ range 4, (unit16+u (d+1))*q (d+1) ≤ C.a*unit16+C.b*u d) :
    ∀ d ∈ range 5, u d ≤ fill C q s d := by
  intro d hd
  induction d with
  | zero => exact start
  | succ d ih =>
    have pos := hq _ hd
    rw [mem_range] at hd
    exact (next_greatest pos (pay d (mem_range.mpr (by omega)))).trans
      (next_mono pos hb (ih (mem_range.mpr (by omega))))

/-! ## The payments of the chain law -/

/-- The part of `ChainLaw` that concerns the chain and the empty label only. -/
abbrev StartLaw (C : ChainTable) (low : ℕ → ℤ) : Prop :=
  (0 ≤ C.b ∧ C.b < baseN ∧ C.z 4 ≤ unit16 ∧ C.z 4*(baseN-C.b) ≤ (C.a-baseN)*unit16) ∧
  (∀ d ∈ range 5, 0 ≤ C.z d) ∧ (∀ d ∈ range 4, C.z d ≤ C.z (d+1)) ∧
  ∀ d ∈ range 5, 1 ≤ d → C.z d ≤ low d

theorem rate_pos (hr : RateLaw m R) {f : Forest} (hf : f ∈ m.labels) {d : ℕ} (hd : d ∈ range 5)
    (b : Bool) : 0 < R.rate b f d :=
  (show (0:ℤ) < baseN by decide).trans_le ((hr.1 f hf d hd).1 b).1

/-- Given `RateLaw` and `StartLaw` for the empty floor row, nonnegative nonempty-label slacks bounded by each rule step suffice. -/
theorem chain_of_rule (hr : RateLaw m R) (start : StartLaw C (S.lower .nil))
    (safe : ∀ f ∈ m.labels, f ≠ .nil → ∀ mode : Bool, ∀ d ∈ range 5, 0 ≤ S.slack mode f d)
    (rule : ∀ f ∈ m.labels, f ≠ .nil → ∀ mode : Bool, ∀ d ∈ range 4,
      S.slack mode f (d+1) ≤ nextSlack C (R.rate mode f (d+1)) (S.slack mode f d)) :
    ChainLaw m R S C := by
  refine ⟨start.1,start.2.1,start.2.2.1,start.2.2.2,fun f hf ne mode ↦ ⟨safe f hf ne mode,fun d hd ↦ ?_⟩⟩
  have pos := rate_pos hr hf (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hd))) mode
  exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl (rule f hf ne mode d hd)) pos.le).trans
    (next_pays pos _)

/-! ## The table made from two columns -/

/-- A column of slacks in one number, 64 bits for each. -/
def word64 (x i : ℕ) : ℤ := (Matched.field x 64 i : ℕ)

/-- The empty label has its own row `e`. It is not paid by a chain step. -/
def slackBy (C : ChainTable) (R : RateTable) (s : Bool → Forest → ℤ) (e : ℕ → ℤ) :
    Bool → Forest → ℕ → ℤ
  | _, .nil => e
  | b, .node c f => fill C (R.rate b (.node c f)) (s b (.node c f))

/-- A stored row where one is given, otherwise the smaller slack of the label itself. -/
def lowBy (C : ChainTable) (R : RateTable) (s : Bool → Forest → ℤ) (e : ℕ → ℤ)
    (low : Forest → Option (ℕ → ℤ)) : Forest → ℕ → ℤ
  | .nil => e
  | .node c f => match low (.node c f) with
    | some row => row
    | none => fun d ↦ min (slackBy C R s e false (.node c f) d) (slackBy C R s e true (.node c f) d)

/-- `s` holds the depth-zero slacks of both modes and `low` the stored floor rows. -/
def floorsBy (C : ChainTable) (R : RateTable) (s : Bool → Forest → ℤ) (e : ℕ → ℤ)
    (low : Forest → Option (ℕ → ℤ)) : FloorTable where
  slack := slackBy C R s e
  lower := lowBy C R s e low

variable {s : Bool → Forest → ℤ} {e : ℕ → ℤ} {low : Forest → Option (ℕ → ℤ)}

theorem floorsBy_zero {f : Forest} (h : f ≠ .nil) (b : Bool) : (floorsBy C R s e low).slack b f 0 = s b f := by
  cases f with
  | nil => contradiction
  | node => rfl

theorem floorsBy_succ {f : Forest} (h : f ≠ .nil) (b : Bool) (d : ℕ) :
    (floorsBy C R s e low).slack b f (d+1) =
      nextSlack C (R.rate b f (d+1)) ((floorsBy C R s e low).slack b f d) := by
  cases f with
  | nil => contradiction
  | node => rfl

/-- `ChainLaw` as it stands. Signs are the only test left at the labels. -/
theorem floorsBy_chain (hr : RateLaw m R) (start : StartLaw C e)
    (safe : ∀ f ∈ m.labels, f ≠ .nil → ∀ mode : Bool, ∀ d ∈ range 5,
      0 ≤ (floorsBy C R s e low).slack mode f d) :
    ChainLaw m R (floorsBy C R s e low) C :=
  chain_of_rule hr start safe fun _ _ ne mode d _ ↦ (floorsBy_succ ne mode d).le

/-! ## The floor law, tested label by label -/

/-- A stored row is nonnegative at depth zero and below both slacks. Other labels pass at once. -/
def rowOk (S : FloorTable) (low : Forest → Option (ℕ → ℤ)) (f : Forest) : Bool := match low f with
  | none => true
  | some row => decide (0 ≤ row 0) && (List.range 5).all fun d ↦
      decide (row d ≤ S.slack false f d) && decide (row d ≤ S.slack true f d)

/-- Promotion, at every label and with no assumption about where rows are stored. -/
def fallOk (S : FloorTable) (f : Forest) : Bool :=
  (List.range 5).all fun d ↦ decide (S.lower (promote f) d ≤ S.lower f d)

private theorem low_le {f : Forest} (h : rowOk (floorsBy C R s e low) low f = true) {d : ℕ}
    (hd : d ∈ range 5) (b : Bool) : (floorsBy C R s e low).lower f d ≤ (floorsBy C R s e low).slack b f d := by
  cases f with
  | nil => cases b <;> exact le_rfl
  | node c f =>
    change lowBy C R s e low (.node c f) d ≤ slackBy C R s e b (.node c f) d
    unfold rowOk at h
    rw [lowBy]
    cases r : low (.node c f) with
    | none => cases b; exacts [min_le_left _ _,min_le_right _ _]
    | some row =>
      simp only [r,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
      have g := h.2 d (mem_range.mp hd)
      cases b
      exacts [g.1,g.2]

/-- `FloorLaw` as it stands, from the two tests. -/
theorem floorsBy_floor (rows : ∀ f ∈ m.labels, rowOk (floorsBy C R s e low) low f = true)
    (falls : ∀ f ∈ m.labels, fallOk (floorsBy C R s e low) f = true) : FloorLaw m (floorsBy C R s e low) :=
  fun f hf d hd ↦ ⟨low_le (rows f hf) hd,by
    have h := falls f hf
    simp only [fallOk,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
    exact h d (mem_range.mp hd)⟩

/-- The floor row at depth zero is nonnegative, as the plan rule needs it. -/
theorem floorsBy_low (he : 0 ≤ e 0) (rows : ∀ f ∈ m.labels, rowOk (floorsBy C R s e low) low f = true)
    (safe : ∀ f ∈ m.labels, f ≠ .nil → ∀ mode : Bool, ∀ d ∈ range 5,
      0 ≤ (floorsBy C R s e low).slack mode f d) :
    ∀ f ∈ m.labels, 0 ≤ (floorsBy C R s e low).lower f 0 := fun f hf ↦ by
  cases f with
  | nil => exact he
  | node c f =>
    have h := rows _ hf
    change 0 ≤ lowBy C R s e low (.node c f) 0
    unfold rowOk at h
    rw [lowBy]
    cases r : low (.node c f) with
    | none => exact le_min (safe _ hf (by simp) false 0 (by simp)) (safe _ hf (by simp) true 0 (by simp))
    | some row =>
      simp only [r,Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.1

end Domino.Motif.Bind.Rule
