import Growth1324.Upper.Check.Rows.Tables.OneRouting
import Growth1324.Upper.Keys.Scan.JoinedScan

/-! Windows of the row test (`Assembly.allBlocks`) that decode each row word once, in both arms.

With canonical codes, `x.code s` is a view of the graph row. The read test uses it at
eight slots, so an unshared view would look the row up eight times. Here each active member of
a window reduces its row word first and hands the eight codes on. -/
namespace BatchZ
open Assembly Graph.Binding Graph.Binding.Mask Coefficient BlockZ Packed

variable {z : Sharded.Input} {a : PlanZ z} (v : ReadZ.PlanR a) (S : KeyPack.Store)

/-- The packed rows are the rows of the packet, and they have no bits above 175. -/
structure Served (z : Sharded.Input) (S : KeyPack.Store) : Prop where
  agree : Agree z.data.d (KeyPack.tables S)
  fit : ∀ i : Addr, S.row i.val < 2^176

/-- For a joined store only the agreement is left to prove. -/
theorem served_joint {J : KeyPack.Joint} (h : Agree z.data.d (KeyPack.tables J.store)) :
    Served z J.store :=
  ⟨h,fun _ => Nat.mod_lt _ (Nat.two_pow_pos 176)⟩

variable {S}

theorem load_code (can : Canonical a) (sv : Served z S) {t : Bool} {i : Addr}
    (same : z.data.p.coarse i.val = t) : (load a t i).code = codesW (S.row i.val) := by
  subst t
  rw [loadEq,can.code i]
  exact codes_word sv.agree i (sv.fit i)

variable (S) (K : Bool → TierK)

/-! ### Single rows -/

def oneWord (i : Addr) : Bool :=
  if z.data.p.use i = 0 then true
  else if z.data.p.coarse i then fixedWord v S true (K true) i
  else fixedWord v S false (K false) i

variable {S}

theorem one_word (can : Canonical a) (sv : Served z S) (i : Addr) :
    oneFree v K i = oneWord v S K i := by
  unfold oneFree oneWord
  by_cases h : z.data.p.use i = 0
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]
    cases e : z.data.p.coarse i with
    | true => exact fixed_word v can sv.agree (K true) (sv.fit i) e
    | false => exact fixed_word v can sv.agree (K false) (sv.fit i) e

/-! ### Dense batches -/

variable (S)

def beforeWord (t : Bool) (i : Addr) (x : BlockZ.Input (z.data.tiers t)) : Bool :=
  Word22.strict (S.row i.val) fun w => beforeFree a v t i { x with code := codesW w }

def batchWord (t : Bool) (xs : List Addr) : Bool :=
  let ids := addresses xs
  let addr := lookup ids
  let rows := Vector.ofFn fun j => load a t (addr j)
  let x := lookup rows
  PayCheck.every (fun j => beforeWord v S t (addr j) (x j)) &&
    stores _ (a.data t) (v.layout t) (a.constants t) (z.policy t) x
      (GlobalCheck.payBook z.data) z.data.p addr

variable {S}

theorem before_word (can : Canonical a) (sv : Served z S) {t : Bool} {i : Addr}
    (same : z.data.p.coarse i.val = t) :
    beforeFree a v t i (load a t i) = beforeWord v S t i (load a t i) := by
  rw [beforeWord,Word22.strict_eq,put_code _ (load_code can sv same)]

theorem batch_word (can : Canonical a) (sv : Served z S) {t : Bool} {xs : List Addr}
    (h : ∀ i ∈ xs, z.data.p.coarse i.val = t) : batchFree v t xs = batchWord v S t xs := by
  have e (j : Fin xs.length) := before_word v can sv (h _ (List.get_mem xs j))
  simp only [batchFree,batchWord,addressesEq,lookupEq,e]

/-! ### Windows -/

variable (S)

def spanWord (j : ℕ) : Bool :=
  let parts := (span j).partition (choose z.data.p)
  let groups := parts.1.partition (tier z.data.p)
  parts.2.all (oneWord v S K) &&
    run (batchWord v S true) 16 groups.1 &&
    run (batchWord v S false) 16 groups.2

def subwindowWord (j : ℕ) : Bool := if j < 384 then spanWord v S K j else false

variable {S}

theorem span_word (can : Canonical a) (sv : Served z S) (j : ℕ) :
    checkSpanFree v K j = spanWord v S K j := by
  have single : oneFree v K = oneWord v S K := funext (one_word v K can sv)
  have up (xs : List Addr) : run (batchFree v true) 16 (xs.partition (tier z.data.p)).1 =
      run (batchWord v S true) 16 (xs.partition (tier z.data.p)).1 := by
    refine run_congr 16 _ fun ys sub => batch_word v can sv fun i hi => ?_
    have m := sub i hi
    rw [List.partition_eq_filter_filter] at m
    exact (List.mem_filter.mp m).2
  have down (xs : List Addr) : run (batchFree v false) 16 (xs.partition (tier z.data.p)).2 =
      run (batchWord v S false) 16 (xs.partition (tier z.data.p)).2 := by
    refine run_congr 16 _ fun ys sub => batch_word v can sv fun i hi => ?_
    have m := sub i hi
    rw [List.partition_eq_filter_filter] at m
    have n := (List.mem_filter.mp m).2
    simp only [Function.comp_apply,Bool.not_eq_true'] at n
    exact n
  unfold checkSpanFree spanWord
  dsimp only
  rw [single,up,down]

/-- Equality with the current window, so rejected windows are covered too. -/
theorem subwindow_word (can : Canonical a) (rows : Rows z) (sv : Served z S) (j : ℕ) :
    subwindowK a v K j = subwindowWord v S K j := by
  rw [subwindow_free v K can rows,subwindowFree,subwindowWord,span_word v K can sv]

end BatchZ

namespace Gauge
open Sharded

/-- With canonical rows, a served store and checked tier constants, graph masks and once-decoded windows give GaugeMask.Windows. -/
theorem windows_word (p : Packet) (K : Bool → BatchZ.TierK) (S : Graph.Binding.KeyPack.Store)
    (can : BatchZ.Canonical (Unified.blocks (packet p)))
    (masks : Complete (input p) Sharded.mask 96) (sv : BatchZ.Served (input p) S)
    (ok : BatchZ.Checked (Unified.blocks (packet p)) K)
    (pass : ∀ j, j < 384 →
      BatchZ.subwindowWord (Unified.reads (packet p)) S K j = true) : GaugeMask.Windows p K := by
  refine ⟨ok,fun j hj => ?_⟩
  rw [BatchZ.subwindow_word _ K can (BatchZ.rows_of_masks masks) sv]
  exact pass j hj

end Gauge
