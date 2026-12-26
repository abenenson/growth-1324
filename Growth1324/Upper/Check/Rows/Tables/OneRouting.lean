import Growth1324.Upper.Check.Keys.RoutedRows
import Growth1324.Upper.Check.Keys.PackedPacket
import Growth1324.Upper.Check.Receipts.Receipts

/-! The row test (`Assembly.allBlocks`) without a second routing check.

The receipts of the graph row check (`Mask.blocksOK`) force the tier and the eight codes of every
row in the plan and graph. The stored tier must match the plan and the stored codes must match the graph for `route_free`.
`Growth1324.Upper.Check.Keys.RoutedRows` has this for one member of a dense batch. Here it is
carried through the single-row arm, the dense batches, the partition, the 384 windows and
`GaugeMask.Windows`. The norm, read and store tests are the original ones.

A view must not be decoded once per use. `fixedWord` reads the row word once and passes
the eight codes to the read test. -/
namespace BatchZ
open Assembly Graph.Binding Graph.Binding.Mask Coefficient BlockZ Packed

variable {z : Sharded.Input} (a : PlanZ z) (v : ReadZ.PlanR a)

/-- The graph row check at every row, in the form that the row test uses. -/
def Rows (z : Sharded.Input) : Prop :=
  ∀ i : Addr, blockOK z.data.d z.data.p z.data.strict i.val = true

theorem rows_of_masks (h : Sharded.Complete z Sharded.mask 96) : Rows z := by
  have all : blocksOK z.data.d z.data.p z.data.strict = true :=
    List.all_eq_true.mpr fun j hj => (h j (List.mem_range.mp hj)).success
  exact fun i => blocks_iff.mp all i.val i.isLt

/-- The routing fields carry no information of their own. -/
structure Canonical (a : PlanZ z) : Prop where
  coarse : ∀ i : Addr, (a.values i).coarse = z.data.p.coarse i.val
  code : ∀ i : Addr, (a.values i).code = codeOf z.data.d i.val

variable {a}

theorem route_free (can : Canonical a) (rows : Rows z) (i : Addr) :
    routeOK z.data.d z.data.p i.val (a.values i).coarse (a.values i).code = true :=
  (route_iff (rows i)).mpr ⟨can.coarse i,can.code i⟩

/-- Accepted rows have canonical fields. No row escapes: the graph row check makes all active. -/
theorem canonical_of_items (rows : Rows z) (ok : ∀ i, ReadZ.item a v i = true) :
    Canonical a := by
  have both (i : Addr) : (a.values i).coarse = z.data.p.coarse i.val ∧
      (a.values i).code = codeOf z.data.d i.val := by
    have live : z.data.p.use i.val ≠ 0 :=
      Nat.pos_iff_ne_zero.mp (block_specification (rows i)).2.1
    have b := ((rowEq a v _ i rfl live).mp (ok i)).1
    rw [loadEq] at b
    exact before_canonical a v _ (rows i) b
  exact ⟨fun i => (both i).1,fun i => (both i).2⟩

/-! ### The single-row arm -/

/-- `fixed` without `routeOK`. The input of the read test is a parameter. -/
def fixedAt (t : Bool) (k : TierK) (i : Addr) (y : BlockZ.Input (z.data.tiers t)) : Bool :=
  let L := a.constants t
  let x := load a t i
  let b := GlobalCheck.payBook z.data
  let q := allowance _ x
  let norm := decide (0 ≤ x.G ∧ ∀ j, 0 ≤ x.B j) && room k.sq.u k.sq.m L.b q &&
    squareK k.sq (dot x.X L.H) q
  let reads := ReadZ.allReads _ (v.layout t) (v.words t) (v.mode t) y
    b z.data.p z.data.u i z.policy
  inputOK _ L x && norm && reads && PayCheck.every (writeK a t k i)

def fixedFree (t : Bool) (k : TierK) (i : Addr) : Bool := fixedAt v t k i (load a t i)

theorem fixed_free (can : Canonical a) (rows : Rows z) {t : Bool} (k : TierK) {i : Addr}
    (same : z.data.p.coarse i.val = t) : fixed a v t k i = fixedFree v t k i := by
  subst t
  have r : routeOK z.data.d z.data.p i.val (load a (z.data.p.coarse i.val) i).coarse
      (load a (z.data.p.coarse i.val) i).code = true := by
    rw [loadEq]
    exact route_free can rows i
  simp only [fixed,fixedFree,fixedAt,r,Bool.and_true]

/-! ### One decode of the row word -/

/-- The eight codes of a packed row. -/
def codesW (w : ℕ) : Fin 8 → ℤ := fun j => ((Word22.field w j.val : ℕ) : ℤ) - 6918

theorem codes_word {S : KeyPack.Store} (h : Agree z.data.d (KeyPack.tables S)) (i : Addr)
    (lt : S.row i.val < 2^176) : codeOf z.data.d i.val = codesW (S.row i.val) := by
  funext j
  have e : codeOf z.data.d i.val j = codeOf (KeyPack.tables S) i.val j := by
    rw [codeOf,codeOf,Tv,Tv,h.rows i.val i.isLt]
  exact e.trans (codeOf_packed lt j)

/-- The row word is reduced once. The stored `code` field is never read. -/
def fixedWord (S : KeyPack.Store) (t : Bool) (k : TierK) (i : Addr) : Bool :=
  Word22.strict (S.row i.val) fun w => fixedAt v t k i { load a t i with code := codesW w }

theorem put_code {n : ℕ} {D : Tier n} (x : BlockZ.Input D) {q : Fin 8 → ℤ} (h : x.code = q) :
    { x with code := q } = x := by
  subst h
  rfl

theorem fixed_word {S : KeyPack.Store} (can : Canonical a)
    (h : Agree z.data.d (KeyPack.tables S)) {t : Bool} (k : TierK) {i : Addr}
    (lt : S.row i.val < 2^176) (same : z.data.p.coarse i.val = t) :
    fixedFree v t k i = fixedWord v S t k i := by
  subst t
  have e : (load a (z.data.p.coarse i.val) i).code = codesW (S.row i.val) := by
    rw [loadEq,can.code i]
    exact codes_word h i lt
  rw [fixedFree,fixedWord,Word22.strict_eq,put_code _ e]

variable (K : Bool → TierK)

/-- `oneK` without routing. -/
def oneFree (i : Addr) : Bool :=
  if z.data.p.use i = 0 then true
  else if z.data.p.coarse i then fixedFree v true (K true) i else fixedFree v false (K false) i

theorem one_free (can : Canonical a) (rows : Rows z) (i : Addr) :
    oneK a v K i = oneFree v K i := by
  unfold oneK oneFree
  by_cases h : z.data.p.use i = 0
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]
    cases e : z.data.p.coarse i with
    | true => exact fixed_free v can rows (K true) e
    | false => exact fixed_free v can rows (K false) e

/-! ### The dense arm -/

theorem before_load (can : Canonical a) (rows : Rows z) {t : Bool} {i : Addr}
    (same : z.data.p.coarse i.val = t) :
    before a v t i (load a t i) = beforeFree a v t i (load a t i) := by
  subst t
  refine before_free a v _ (rows i) ?_ ?_
  · rw [loadEq]
    exact can.coarse i
  · rw [loadEq]
    exact can.code i

/-- `batch` without routing. -/
def batchFree (t : Bool) (xs : List Addr) : Bool :=
  let ids := addresses xs
  let addr := lookup ids
  let rows := Vector.ofFn fun j => load a t (addr j)
  let x := lookup rows
  PayCheck.every (fun j => beforeFree a v t (addr j) (x j)) &&
    stores _ (a.data t) (v.layout t) (a.constants t) (z.policy t) x
      (GlobalCheck.payBook z.data) z.data.p addr

theorem batch_free (can : Canonical a) (rows : Rows z) {t : Bool} {xs : List Addr}
    (h : ∀ i ∈ xs, z.data.p.coarse i.val = t) : batch a v t xs = batchFree v t xs := by
  have e (j : Fin xs.length) := before_load v can rows (h _ (List.get_mem xs j))
  simp only [batch,batchFree,addressesEq,lookupEq,e]

/-- A run calls its test on sublists only. -/
theorem run_congr {f g : List Addr → Bool} (h : ℕ) (xs : List Addr)
    (same : ∀ ys : List Addr, (∀ i ∈ ys, i ∈ xs) → f ys = g ys) : run f h xs = run g h xs := by
  induction h generalizing xs with
  | zero => rfl
  | succ h ih =>
    rw [run,run,same _ fun _ hi => List.mem_of_mem_take hi,
      ih _ fun ys sub => same ys fun i hi => List.mem_of_mem_drop (sub i hi)]

/-! ### Windows -/

def checkSpanFree (j : ℕ) : Bool :=
  let parts := (span j).partition (choose z.data.p)
  let groups := parts.1.partition (tier z.data.p)
  parts.2.all (oneFree v K) &&
    run (batchFree v true) 16 groups.1 &&
    run (batchFree v false) 16 groups.2

def subwindowFree (j : ℕ) : Bool := if j < 384 then checkSpanFree v K j else false

/-- Both arms of the partition see rows of the tier that their test is typed for. -/
theorem span_free (can : Canonical a) (rows : Rows z) (j : ℕ) :
    checkSpan a v (oneK a v K) j = checkSpanFree v K j := by
  have single : oneK a v K = oneFree v K := funext (one_free v K can rows)
  have up (xs : List Addr) : run (batch a v true) 16 (xs.partition (tier z.data.p)).1 =
      run (batchFree v true) 16 (xs.partition (tier z.data.p)).1 := by
    refine run_congr 16 _ fun ys sub => batch_free v can rows fun i hi => ?_
    have m := sub i hi
    rw [List.partition_eq_filter_filter] at m
    exact (List.mem_filter.mp m).2
  have down (xs : List Addr) : run (batch a v false) 16 (xs.partition (tier z.data.p)).2 =
      run (batchFree v false) 16 (xs.partition (tier z.data.p)).2 := by
    refine run_congr 16 _ fun ys sub => batch_free v can rows fun i hi => ?_
    have m := sub i hi
    rw [List.partition_eq_filter_filter] at m
    have n := (List.mem_filter.mp m).2
    simp only [Function.comp_apply,Bool.not_eq_true'] at n
    exact n
  unfold checkSpan checkSpanFree
  dsimp only
  rw [single,up,down]

theorem subwindow_free (can : Canonical a) (rows : Rows z) (j : ℕ) :
    subwindowK a v K j = subwindowFree v K j := by
  rw [subwindowK,subwindowFree,span_free v K can rows]

end BatchZ

namespace Gauge
open Sharded Assembly

/-- The packet with its routing fields defined from the graph row and the plan. No code
numeral is stored. -/
def view (p : Packet) : Packet :=
  { p with values := fun i =>
      { p.values i with coarse := p.p.coarse i.val, code := codeOf p.d i.val } }

theorem view_canonical (p : Packet) : BatchZ.Canonical (Unified.blocks (packet (view p))) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

theorem put_fields {n : ℕ} {D : Tier n} (x : BlockZ.Input D) {c : Bool} {q : Fin 8 → ℤ}
    (h : x.coarse = c) (g : x.code = q) : { x with coarse := c, code := q } = x := by
  subst h
  subst g
  rfl

/-- An accepted packet is its own view, so the view excludes no accepted packet. -/
theorem view_self {p : Packet} (h : BatchZ.Canonical (Unified.blocks (packet p))) :
    view p = p := by
  have e : (fun i : Fin 392348 =>
      { p.values i with coarse := p.p.coarse i.val, code := codeOf p.d i.val }) = p.values :=
    funext fun i => put_fields (p.values i) (h.coarse i) (h.code i)
  exact congrArg (fun q => ({ p with values := q } : Packet)) e

/-- With canonical fields and checked constants, the graph masks and passing windows without routing give GaugeMask.Windows. -/
theorem windows_free (p : Packet) (K : Bool → BatchZ.TierK)
    (can : BatchZ.Canonical (Unified.blocks (packet p)))
    (masks : Complete (input p) Sharded.mask 96)
    (ok : BatchZ.Checked (Unified.blocks (packet p)) K)
    (free : ∀ j, j < 384 → BatchZ.subwindowFree (Unified.reads (packet p)) K j = true) :
    GaugeMask.Windows p K := by
  refine ⟨ok,fun j hj => ?_⟩
  rw [BatchZ.subwindow_free _ K can (BatchZ.rows_of_masks masks)]
  exact free j hj

/-- For given receipts of the graph row check and checked tier constants, the two families of windows
are equivalent once the routing fields are canonical. -/
theorem windows_free_iff (p : Packet) (K : Bool → BatchZ.TierK)
    (can : BatchZ.Canonical (Unified.blocks (packet p)))
    (masks : Complete (input p) Sharded.mask 96)
    (ok : BatchZ.Checked (Unified.blocks (packet p)) K) :
    GaugeMask.Windows p K ↔
      ∀ j, j < 384 → BatchZ.subwindowFree (Unified.reads (packet p)) K j = true := by
  refine ⟨fun h j hj => ?_,windows_free p K can masks ok⟩
  rw [← BatchZ.subwindow_free _ K can (BatchZ.rows_of_masks masks)]
  exact h.valid j hj

end Gauge
