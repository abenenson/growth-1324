module

public import Growth1324.Lower.Finite.Sites.Replay.RowBook

/-! # Replaying each pass and both modes

A trace supplies candidate partial sums. The checker replays their defining
inequalities, including the zero padding before an interior pass starts.
The checked lower endpoint of a fee is the only external input to a pass. -/
@[expose] public section
namespace Domino.Motif.Bind.PackedSite
open Forest Checker Checker.Direct Checker.Direct.Cuts Finset

def capWord (B : Book) : Hint → ℕ
  | .initial d => if d ≤ 4 then wide (capAt (rowOf B .nil) d) else wide base
  | .seen b p d =>
    if d ≤ 4 then
      if b then wide (upperAt (rowOf B p) d) else wide (rateAt (rowOf B p) false d)
    else wide base

theorem capWord_eq (B : Book) (t : Hint) : (capWord B t : ℤ) = capN (ratesOf B) t := by
  cases t with
  | initial d =>
    by_cases h : d ≤ 4
    · rw [capWord,capN,ite_eq_left h,ite_eq_left h]; rfl
    rw [capWord,capN,ite_eq_right h,ite_eq_right h]
    exact up_base
  | seen b p d =>
    by_cases h : d ≤ 4
    · rw [capWord,capN,ite_eq_left h,ite_eq_left h]
      cases b <;> rfl
    rw [capWord,capN,ite_eq_right h,ite_eq_right h]
    exact up_base

/-- The unmasked source is always the false-mode slack, even in a masked outer trace.
`floorsOK` in `RowBook` checks `exactH` against the false-mode slack at depth zero. -/
def seenWord (r : Row) (masked : Bool) (d : ℕ) : ℕ :=
  if masked then r.lower d else r.slack false d

def anchorOK (B : Book) (w : ℕ) : Hint → Bool
  | .initial d =>
    if d = 0 then Form.le (field w) (field (B.tape.z 1)) &&
      Form.le (field w) (field ((rowOf B .nil).lower 0))
    else Form.le (field w) (field (B.tape.z (min d 4)))
  | .seen b p d =>
    if d ≤ 4 then
      let s := field (seenWord (rowOf B p) b d)
      if d = 0 then Form.le (field w) s
      else Form.either (field w) s (field w) (field (B.tape.z (min d 4)))
    else Form.le (field w) (field (B.tape.z 4))

theorem anchor_sound {B : Book} {w : ℕ} {t : Hint} (h : anchorOK B w t = true)
    (a : Fin 80) : value a w ≤ storedN (floorsOf B a) (chainAt B a) t := by
  cases t with
  | initial d =>
    rw [anchorOK] at h
    rw [storedN]
    by_cases e : d = 0
    · rw [ite_eq_left e] at h ⊢
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
      exact le_min (Form.le_sound u a) (Form.le_sound v a)
    rw [ite_eq_right e] at h ⊢
    exact Form.le_sound h a
  | seen b p d =>
    rw [anchorOK] at h
    rw [storedN]
    by_cases small : d ≤ 4
    · rw [ite_eq_left small] at h ⊢
      dsimp only at h
      by_cases e : d = 0
      · rw [ite_eq_left e] at h ⊢
        cases b <;> exact Form.le_sound h a
      rw [ite_eq_right e] at h ⊢
      rcases Form.either_sound h a with u|u
      · apply le_max_of_le_left
        cases b <;> exact u
      exact le_max_of_le_right u
    rw [ite_eq_right small] at h ⊢
    exact Form.le_sound h a

def trigger (p : Forest) (j : ℕ) : Forest := Context.trim (nodes p-j) p

def stepWord (B : Book) (p : Forest) (j : ℕ) : ℕ :=
  if j ≤ nodes p then
    (if j = 1 then wide B.tape.b else 0) + wide (rowOf B (trigger p j)).keep
  else 0

def incForm (B : Book) (p : Forest) (j : ℕ) : Form :=
  if j ≤ nodes p then
    .plus (field (if j = 1 then B.tape.a else 0)) (field (rowOf B (trigger p j)).inc)
  else .scalar 0

section
variable {κ : Type}

/-- Fees refer to the same run table, picks and bills used by the site.
Neither this interface nor the tape supplies a pass, chain or rate conclusion. -/
structure Fees (B : Book) (a : Fin 80) (m : Menu) (codes : Forest → Code)
    (L : List (Code × κ)) (T : RunTable) (D : BillTable) : Prop where
  keep : ∀ f ∈ m.labels, f ≠ .nil → up (rowOf B f).keep ≤ T.keep (codes f)
  inc : ∀ f ∈ m.labels, f ≠ .nil → value a (rowOf B f).inc ≤ T.keep (codes f) +
    if pickOf L (codes f) = none then 0 else D.lo (codes f)

variable {B : Book} {a : Fin 80} {m : Menu} {codes : Forest → Code}
    {L : List (Code × κ)} {T : RunTable} {D : BillTable}
    {p q : Forest} {u : ℕ} {mode : Bool}

theorem fees_sound (F : Fees B a m codes L T D) (hp : p ∈ m.labels) {j : ℕ} (hj : 0 < j) :
    (0 ≤ (stepWord B p j : ℤ) ∧ (stepWord B p j : ℤ) ≤
      if j ≤ nodes p then lowStep codes T (chainAt B a) p j else 0) ∧
    (0 ≤ Form.read a (incForm B p j) ∧ Form.read a (incForm B p j) ≤
      if j ≤ nodes p then lowInc codes L T (chainAt B a) D p j else 0) := by
  by_cases le : j ≤ nodes p
  · have mem : trigger p j ∈ m.labels := trim_mem hp _
    have ne : trigger p j ≠ .nil := by
      intro e
      have t := Context.trim_nodes (nodes p-j) p
      rw [← trigger,e,nodes] at t
      omega
    have k := F.keep _ mem ne
    have i := F.inc _ mem ne
    simp only [stepWord,incForm,ite_eq_left le,Nat.cast_add,cast_wide,read_plus,read_field,
      lowStep,lowInc]
    refine ⟨⟨add_nonneg (Int.natCast_nonneg _) (up_nn _),add_le_add ?_ k⟩,
      add_nonneg (value_nn _ _) (value_nn _ _),add_le_add ?_ i⟩
    · split <;> exact le_rfl
    · split
      · exact le_rfl
      exact (value_zero a).le
  simp [stepWord,incForm,le,read_scalar]

def passTable (B : Book) (a : Fin 80) (t : Trace) (q : Forest) (u : ℕ) : PassTable where
  step k := stepWord B q (u-k)
  inc k := Form.read a (incForm B q (u-k))
  V k := value a (t.V u k)

def endAt (p : Forest) (u : ℕ) := if u = nodes p then p else kid p u

def planTable (B : Book) (a : Fin 80) (mode : Bool) (p : Forest) : PlanTable :=
  let t := (rowOf B p).trace mode
  ⟨fun k ↦ value a (t.H k),fun u ↦ passTable B a t (endAt p u) u⟩

def passOK (B : Book) (mode : Bool) (p : Forest) (u : ℕ) : Bool :=
  let t := (rowOf B p).trace mode
  let q := endAt p u
  (t.V u 0 == 0) && every u fun k ↦
    let c := capWord B (Hint.read mode p k)
    let s := stepWord B q (u-k)
    let i := incForm B q (u-k)
    decide (0 < c) &&
    Form.le (.times (.times (field (t.V u (k+1))) one) c)
      (.plus (.plus (.times (.times (field (t.V u k)) one) one) (.times (.times i one) c))
        (.times (.times (field (t.H k)) s) c))

theorem pass_sound (F : Fees B a m codes L T D) (hq : q ∈ m.labels)
    (e : endAt p u = q) (ok : passOK B mode p u = true) :
    PassLaw (fun k ↦ capN (ratesOf B) (Hint.read mode p k)) (planTable B a mode p).H
      (lowStep codes T (chainAt B a) q) (lowInc codes L T (chainAt B a) D q)
      (nodes q) u ((planTable B a mode p).pass u) := by
  subst q
  obtain ⟨z,steps⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · change value a (((rowOf B p).trace mode).V u 0) = 0
    rw [eq_of_beq z,value_zero]
  intro k hk
  have lt := mem_range.mp hk
  obtain ⟨pos,ineq⟩ := Bool.and_eq_true_iff.mp (atRow steps lt)
  obtain ⟨st,inc⟩ := fees_sound F hq (show 0 < u-k by omega)
  have h := Form.le_sound ineq a
  simp only [read_plus,read_times,read_field,cast_one,capWord_eq] at h
  refine ⟨?_,value_nn _ _,st,inc,?_⟩
  · change 0 < capN (ratesOf B) (Hint.read mode p k)
    rw [← capWord_eq]
    exact Int.natCast_pos.mpr (of_decide_eq_true pos)
  rw [mul_comm (value a (((rowOf B p).trace mode).H k))] at h
  exact h

/-- Check both endpoints of the rounding interval at depth zero. In particular a
zero slack can never cover a numerator strictly below the required payment. -/
def terminal (y s r : ℕ) : Bool :=
  Form.le (payment s r) (.times (field y) one) &&
  Form.le (.plus (.times (field y) one) (.scalar 1))
    (.times (.plus (.plus (.scalar one) (field s)) (fixed 1)) (wide r))

theorem terminal_sound {y s r : ℕ} (ok : terminal y s r = true) (a : Fin 80) :
    (unit16+value a s)*up r ≤ value a y*unit16 ∧
    value a y*unit16 < (unit16+value a s+up 1)*up r := by
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp ok
  have l := Form.le_sound lo a
  have h := Form.le_sound hi a
  rw [read_payment,read_times,read_field,cast_one] at l
  simp only [read_plus,read_times,read_field,read_scalar,read_fixed,cast_one,cast_wide,
    Nat.cast_one] at h
  exact ⟨l,Int.add_one_le_iff.mp h⟩

def earlierOK (B : Book) (mode : Bool) (p : Forest) (j : ℕ) : Bool :=
  let t := (rowOf B p).trace mode
  let h := Hint.read mode p j
  let left : Form := .times (.plus (field (t.H j)) (.scalar one)) (capWord B h)
  anchorOK B (t.anchor j) h &&
    if kid p j = .nil then
      Form.either (field (t.H j)) (field (t.anchor j)) left (renewal B (t.H (j-1)))
    else passOK B mode p j &&
      Form.either (field (t.H j)) (field (t.anchor j)) left (.times (field (t.V j j)) one)

def planOK (B : Book) (mode : Bool) (p : Forest) : Bool :=
  let r := rowOf B p
  let t := r.trace mode
  let n := nodes p
  every n (fun k ↦ narrow (t.H k) && decide (0 < capWord B (Hint.read mode p k))) &&
  anchorOK B (t.H 0) (Hint.read mode p 0) &&
  every (n-1) (fun k ↦ earlierOK B mode p (k+1)) &&
  passOK B mode p n &&
  terminal (t.V n n) (r.slack mode 0) (rateAt r mode 0)

theorem kid_mem (hp : p ∈ m.labels) {j : ℕ} (hj : j < nodes p) : kid p j ∈ m.labels := by
  have l : j < (Context.trace p).length := by rwa [Context.trace,Context.scan_length]
  have t := List.getElem?_eq_getElem l
  rw [kid,t,Option.getD_some]
  exact m.internal _ hp _ (List.mem_map_of_mem (List.getElem_mem l))

theorem plan_sound (F : Fees B a m codes L T D) (hp : p ∈ m.labels)
    (ok : planOK B mode p = true) :
    PlanLaw (ratesOf B) (floorsOf B a) (chainAt B a) codes L T D mode p
      (planTable B a mode p) := by
  simp only [planOK,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨caps,start⟩,earlier⟩,last⟩,finish⟩ := ok
  refine ⟨?_,anchor_sound start a,?_,pass_sound F hp (by simp [endAt]) last,
    (terminal_sound finish a).1⟩
  · intro k hk
    rw [← capWord_eq]
    exact ⟨value_nn _ _,Int.natCast_pos.mpr
      (of_decide_eq_true (Bool.and_eq_true_iff.mp (atRow caps (mem_range.mp hk))).2)⟩
  intro k _ lt
  have step := atRow earlier (show k < nodes p-1 by omega)
  simp only [earlierOK,Bool.and_eq_true,Nat.add_sub_cancel] at step
  obtain ⟨anchor,step⟩ := step
  have an := anchor_sound anchor a
  constructor
  · intro nil
    rw [ite_eq_left nil] at step
    rcases Form.either_sound step a with stored|next
    · exact Or.inl (stored.trans an)
    simp only [read_times,read_plus,read_field,read_scalar,cast_one,capWord_eq,read_renewal] at next
    exact Or.inr next
  · intro ne
    rw [ite_eq_right ne] at step
    obtain ⟨pass,branch⟩ := Bool.and_eq_true_iff.mp step
    refine ⟨pass_sound F (kid_mem hp lt) (ite_eq_right (ne_of_lt lt)) pass,?_⟩
    rcases Form.either_sound branch a with stored|next
    · exact Or.inl (stored.trans an)
    simp only [read_times,read_plus,read_field,read_scalar,cast_one,capWord_eq] at next
    exact Or.inr next

end
end Domino.Motif.Bind.PackedSite
