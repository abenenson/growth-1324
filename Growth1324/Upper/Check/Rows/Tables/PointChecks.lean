import Growth1324.Upper.Check.Rows.Tables.Source

/-! The point checks use signed scalar rounding. Packed readback is only
needed here to relate these checks to the original guards in `near_iff` and `ceilPair_iff`. -/
namespace SliceGuard
open Folded.Order hiding source
open Folded.Order.Arithmetic Assembly Signed BoundaryParts Packed

def Four (r : Slice) (b : Boundary) : Prop :=
  spec (source r 60) ∧ spec (source b.dotWord 60) ∧ spec (source b.tokenWord 30) ∧
  spec (source b.sumWord 0)

def Two (t : ℕ) (r : BudgetRow) : Prop :=
  spec (source r.value t) ∧ spec (source r.returned 30)

def near (r : Slice) (b : Boundary) (p : ℤ × ℤ) (u x : ℤ) : Bool :=
  let a := scaledToken u
  let y := rd 30 .nearest a + rd 60 .nearest p.2
  point r .nearest p.1 && point b.dotWord .nearest p.2 &&
    point b.tokenWord .nearest a && point b.sumWord .nearest y && decide (x = y)

theorem near_iff (r : Slice) (b : Boundary) (p : ℤ × ℤ) (u x : ℤ) :
    (readOK r 60 p.1 && boundaryOK b p.2 u x) = true ↔
      Four r b ∧ near r b p u x = true := by
  simp only [Bool.and_eq_true,boundaryOK,decide_eq_true_eq,near,Four]
  constructor
  · rintro ⟨hr,hd,ht,hs,hx⟩
    rw [read_ok hs,zero_shift] at hx
    rw [read_ok ht,read_ok hd] at hx hs
    rw [nearest_iff] at hr hd ht hs
    exact ⟨⟨hr.1,hd.1,ht.1,hs.1⟩,⟨⟨⟨hr.2,hd.2⟩,ht.2⟩,hs.2⟩,hx⟩
  rintro ⟨⟨r0,d0,t0,s0⟩,⟨⟨⟨hr,hd⟩,ht⟩,hs⟩,hx⟩
  have d := (nearest_iff _ _ _).mpr ⟨d0,hd⟩
  have t := (nearest_iff _ _ _).mpr ⟨t0,ht⟩
  have s := (nearest_iff _ _ _).mpr ⟨s0,hs⟩
  refine ⟨(nearest_iff _ _ _).mpr ⟨r0,hr⟩,d,t,?_,?_⟩
  · rwa [read_ok t,read_ok d]
  rwa [read_ok s,zero_shift]

def ceilPair (t : ℕ) (r : BudgetRow) (p u : ℤ) (f : ℤ → Bool) : Bool :=
  let a := scaledToken u
  (point r.value .up p && point r.returned .up a) &&
    f (rd t .up p - 1 - rd 30 .up a)

theorem ceilPair_iff (t : ℕ) (r : BudgetRow) (p u : ℤ) (f : ℤ → Bool) :
    ((upOK r.value t p && upOK r.returned 30 (scaledToken u)) &&
      f (net (amount t r) r.returned)) = true ↔
      Two t r ∧ ceilPair t r p u f = true := by
  simp only [ceilPair,Bool.and_eq_true,Two,net,amount]
  constructor
  · rintro ⟨⟨hv,hr⟩,h⟩
    rw [upward hv,upward hr] at h
    rw [upward_iff] at hv hr
    exact ⟨⟨hv.1,hr.1⟩,⟨hv.2,hr.2⟩,h⟩
  rintro ⟨⟨a,b⟩,⟨hv,hr⟩,h⟩
  have v := (upward_iff _ _ _).mpr ⟨a,hv⟩
  have r' := (upward_iff _ _ _).mpr ⟨b,hr⟩
  exact ⟨⟨v,r'⟩,by rwa [upward v,upward r']⟩

variable {n : ℕ} (D : Tier n) (v : Hoist.Features n) (M : Hoist.Matrix D)

def slot (limit : ℕ) (z : Reserve n) (l : Fin D.m) : Bool :=
  let k := D.idx l
  let b := D.S k z
  let x := D.X z k
  let sq := (D.rows z).block
  near (D.R k z) b (Hoist.dots D v M l z.2 z.1)
    (digit D.pack (D.word z.2) (index D.pack l.val z.1)) x &&
    (position D.m D.pack.a D.pack.w l.val b.sumWord sq && field limit l.val x sq)

def row (p : Pattern) (z : Reserve n) : Bool :=
  let r := D.rows z
  let s := 30+D.pack.a
  ceilPair D.t r (Hoist.upper D v z.2 z.1)
    (digit D.pack (D.word z.2) (index D.pack (2*D.m) z.1))
    (fun y => whole s D.m p r.block && compareSquare r.block s D.m y)

theorem slot_iff (z : Reserve n) (l : Fin D.m) :
    combined D v M z l = true ↔
      Four (D.R (D.idx l) z) (D.S (D.idx l) z) ∧ slot D v M (2^D.w) z l = true := by
  unfold combined withLimit slot
  dsimp only
  rw [Bool.and_eq_true,near_iff,and_assoc,Bool.and_eq_true (a := near ..)]

theorem row_iff (p : Pattern) (z : Reserve n) :
    upAt D v p z = true ↔ Two D.t (D.rows z) ∧ row D v p z = true :=
  ceilPair_iff _ _ _ _ (fun y => whole (30+D.pack.a) D.m p (D.rows z).block &&
    compareSquare (D.rows z).block (30+D.pack.a) D.m y)

structure Valid (D : Tier n) : Prop where
  slots : ∀ z l, Four (D.R (D.idx l) z) (D.S (D.idx l) z)
  rows : ∀ z, Two D.t (D.rows z)

end SliceGuard
