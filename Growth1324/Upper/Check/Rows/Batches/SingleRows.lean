import Growth1324.Upper.Check.Rows.Batches.BatchWindows

/-! Tier constants for the single-row part of a batch window.
The caller supplies two records and checks them once. Only the dispatch and data
accesses depend on the address. The guard binds the tag even for equal layouts. -/

namespace BatchZ
open Assembly Graph.Binding Graph.Binding.Mask Coefficient BlockZ Packed

/-- The two square words are checked separately, also when the rank is zero. -/
structure SquareK where
  u : ℕ
  m : ℕ
  shift : ℤ
  bias : ℤ
  mask : ℕ
  target : ℕ
  deriving DecidableEq

/-- The row scale and square rank come from different parts of the packet. -/
structure TierK where
  tag : Bool
  sq : SquareK
  t : ℕ
  r : ℕ
  width : ℕ
  offset : ℤ
  rowBias : ℤ
  rowMask : ℕ
  rowTarget : ℕ
  rowLo : ℤ
  scale : ℤ
  deriving DecidableEq

variable {z : Sharded.Input} (a : PlanZ z)

/-- Reference values for validation only. -/
def expected (t : Bool) : TierK :=
  let L := a.constants t
  let m := (z.data.tiers t).r
  let n := 2*m+2*m-1
  let r := (a.data t).r
  let P := z.policy t
  ⟨t, ⟨L.u, m, base ((L.u+1)*(2*m-1)), bias L.u n,
      BlockZ.mask L.u n (middle m) (fun _ => L.u), target L.u n (middle m)⟩,
    L.t, r, P.width, P.offset, bias L.t 26,
    BlockZ.mask L.t 26 (fun _ => true) (fun i => bits P r (index i)),
    target L.t 26 (fun _ => true), word L.t (lo P r), -base (r+1)⟩

/-- A record is valid only for its named tier and the current plan. -/
def constsOK (t : Bool) (k : TierK) : Bool := decide (k = expected a t)

/-- Both guards must pass even when one tier has no leftover rows. -/
def Checked (K : Bool → TierK) : Prop := ∀ t, constsOK a t (K t) = true

theorem constsOK_iff (t : Bool) (k : TierK) :
    constsOK a t k = true ↔ k = expected a t := by simp [constsOK]

theorem expectedChecked : Checked a (expected a) :=
  fun t => (constsOK_iff a t _).mpr rfl

/-- Keep the degenerate square branch ahead of the packed test. -/
def squareK (k : SquareK) (y q : ℤ) : Bool :=
  if k.m = 0 then decide (0 ≤ q)
  else test (k.shift * (2*q) - y*y) k.bias k.mask k.target

/-- The output and its padding are still checked for each used slot. -/
def rowTestK (P : Policy) (k : TierK) (v : ℤ) (w : FreeRound.Vec) : Bool :=
  decide (∀ j, pad P j → w j = 0) &&
    test (v + k.scale * word k.t w + k.rowLo) k.rowBias k.rowMask k.rowTarget

theorem squareKEq (t : Bool) (y q : ℤ) :
    squareK (expected a t).sq y q = squareTest (a.constants t).u (z.data.tiers t).r y q :=
  rfl

theorem rowTestKEq (t : Bool) (v : ℤ) (w : FreeRound.Vec) :
    rowTestK (z.policy t) (expected a t) v w =
      rowTest (z.policy t) (a.constants t).t (a.data t).r v w :=
  rfl

/-- Preserve the used-slot guard, output bound and capped column address. -/
def writeK (t : Bool) (k : TierK) (i : Addr) (s : Fin 8) : Bool :=
  let L := a.constants t
  let b := GlobalCheck.payBook z.data
  if Used z.data.p i s then
    outputOK _ L (b.out i s) &&
      rowTestK (z.policy t) k (dot (dataVec _ (load a t i)) (L.C (Floor.cap s))) (b.out i s)
  else true

theorem writeKEq (t : Bool) (i : Addr) :
    writeK a t (expected a t) i =
      BlockZ.write _ (a.data t) (a.constants t) (load a t i) (GlobalCheck.payBook z.data)
        z.data.p i (z.policy t) := by
  funext s
  simp only [writeK, BlockZ.write, rowTestKEq]

variable (v : ReadZ.PlanR a)

/-- Single active row at a fixed tier. The mask words are all projections of k. -/
def fixed (t : Bool) (k : TierK) (i : Addr) : Bool :=
  let L := a.constants t
  let x := load a t i
  let b := GlobalCheck.payBook z.data
  let q := allowance _ x
  let norm := decide (0 ≤ x.G ∧ ∀ j, 0 ≤ x.B j) && room k.sq.u k.sq.m L.b q &&
    squareK k.sq (dot x.X L.H) q
  let reads := ReadZ.allReads _ (v.layout t) (v.words t) (v.mode t) x
    b z.data.p z.data.u i z.policy
  inputOK _ L x && routeOK z.data.d z.data.p i x.coarse x.code && norm && reads &&
    PayCheck.every (writeK a t k i)

/-- Substitution restores both parts of the original row. -/
theorem fixedEq (t : Bool) (k : TierK) (ok : constsOK a t k = true) (i : Addr) :
    fixed a v t k i = (before a v t i (load a t i) && after a t i) := by
  refine (congrArg (fun u => fixed a v t u i) ((constsOK_iff a t k).mp ok)).trans ?_
  unfold fixed before after storeZ normTest
  simp only [writeKEq, squareKEq, show (expected a t).sq.u = (a.constants t).u from rfl,
    show (expected a t).sq.m = (z.data.tiers t).r from rfl]

theorem activeEq (t : Bool) (k : TierK) (ok : constsOK a t k = true) (i : Addr)
    (same : z.data.p.coarse i = t) (active : z.data.p.use i ≠ 0) :
    fixed a v t k i = ReadZ.item a v i := by
  rw [fixedEq a v t k ok i, Bool.eq_iff_iff, Bool.and_eq_true]
  exact (rowEq a v t i same active).symm

variable (K : Bool → TierK)

/-- Inactive rows skip the load. Each active branch passes a literal tier. -/
def oneK (i : Addr) : Bool :=
  if z.data.p.use i = 0 then true
  else if z.data.p.coarse i then fixed a v true (K true) i else fixed a v false (K false) i

/-- Unbatched equivalence needs no read readiness or density assumption. -/
theorem oneEq (ok : Checked a K) (i : Addr) : oneK a v K i = ReadZ.item a v i := by
  by_cases h : z.data.p.use i = 0
  · simp [oneK, ReadZ.item, h]
  rw [oneK, ite_eq_right h]
  cases e : z.data.p.coarse i with
  | false => exact activeEq a v false _ (ok false) i e h
  | true => exact activeEq a v true _ (ok true) i e h

/-- Only the unbatched arm changes. The two dense runs use the original code. -/
def subwindowK (j : ℕ) : Bool :=
  if j < 384 then checkSpan a v (oneK a v K) j else false

/-- Boolean equality includes every invalid index and the short final span. -/
theorem subwindowEq (ok : Checked a K) (j : ℕ) :
    subwindowK a v K j = subwindow a v j := by
  rw [subwindowK, funext (oneEq a v K ok)]
  rfl

end BatchZ
