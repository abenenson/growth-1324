import Growth1324.Upper.Check.Receipts.SharedNumbering
import Growth1324.Upper.Check.Basis.BasisPacket

/-! One numbered packet for the packed header and integer block checks.
`sameBundle` identifies the BasisPacket construction. `exact_iff` isolates
tree validation and packed room. `endpoint` feeds restored windows to BasisPacket. -/

namespace Gauge
open Assembly Folded.Order.Arithmetic Sharded PayTab

/-- Only the integer tables supply the reserve columns and expansion. -/
structure Sheet where
  k : ℕ
  r : ℕ
  m : ℕ
  l : ℕ
  pick : Fin k ↪ Fin 26
  idx : Fin m ≃ Lane r k
  pack : Folded.Order.Plan
  A : Table (Col k) (Col k)
  H : Table (Fin r) (Col k)
  Z : Table (Fin r) (Col k)
  a : Col k → ℤ
  dual : Col k → ℤ
  z : ℕ
  X : Signed.Reserve 16796 → Lane r k → ℤ
  word : Fin 16796 → ℕ
  t : ℕ
  w : ℕ
  c : Table (Fin 8) (Fin 26)
  table : Vector (RowSource.Row m t) (16796*8)
  basis : BasisZ.Tables 16796 l

/-- Compute the two rational fields from the integer basis tables and their scales. -/
def deck (s : Sheet) : RowSource.Deck 16796 :=
  ⟨s.k,s.r,s.m,s.l,s.pick,s.idx,s.pack,s.A,s.H,s.Z,s.a,s.dual,s.z,s.X,s.word,s.t,s.w,
    s.c,s.table,fun z l => (s.basis.X z.1 l z.2 : ℚ) / 2^(40+s.basis.σF),
    fun z l => (s.basis.Y z.1 l z.2 : ℚ) / 2^(40+s.basis.σR)⟩

/-- Block layout choices after the sheet has fixed F and R. -/
structure Layout (s : Sheet) where
  r : ℕ
  g : ℕ
  a : ℕ
  h : ℕ
  inv : Fin 26 → Option (Fin s.k)
  constants : BlockZ.TablesZ (RowSource.tier (deck s))
  words : ReadZ.Words (RowSource.tier (deck s))
  mode : Bool

def side (s : Sheet) (v : Layout s) : Unified.Side (RowSource.tier (deck s)) :=
  ⟨v.r,v.g,v.a,s.basis.σR,s.basis.R,⟨v.h,s.basis.σF,s.basis.F,v.inv⟩,
    v.constants,v.words,v.mode⟩

/-- Fix both sheets and the mask before typing rows. -/
structure Packet where
  q : ExactGap.Weights
  gauge : Contour.State → ℕ
  features : Contour.Site → List ℕ
  tree : Folded.Order.Tree
  h : Graph.Word → ℤ
  out : ℕ → ℕ → FreeRound.Vec
  label : ℕ → FreeRound.Vec
  tags : Graph.Word → List ℕ
  freeGauge : Graph.Word → ℤ
  free : FreeRound.MapF
  d : Graph.Binding.Tables
  p : Graph.Binding.Mask.Plan
  strict : Bool
  u : CopiesInt
  sheets : Bool → Sheet
  layout : (t : Bool) → Layout (sheets t)
  values : (i : Fin 392348) → BlockZ.Input (RowSource.tier (deck (sheets (p.coarse i.val))))
  policy : Bool → Coefficient.Policy
  move : Unified.Move

variable (p : Packet)

/-- A single projection supplies all plans, rows and tiers. -/
def packet : Unified.Packet :=
  ⟨p.q,p.gauge,p.features,p.tree,p.h,p.out,p.label,p.tags,p.freeGauge,p.free,p.d,p.p,
    p.strict,p.u,fun t => deck (p.sheets t),fun t => side (p.sheets t) (p.layout t),
    p.values,p.policy,p.move⟩

abbrev bundle := Unified.bundle (packet p)
abbrev input := Unified.input (packet p)
abbrev tables : BasisHeader.Data (input p) := fun t => (p.sheets t).basis

/-- Both reserve equalities and the whole expansion agree definitionally. -/
theorem binds : BasisHeader.Binds (input p) (tables p) :=
  fun _ => ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,rfl⟩

/-- Equality includes every dependent row, the numbering and the transfer. -/
theorem sameBundle : BasisPacket.construct (bundle p) (tables p) = bundle p :=
  BasisPacket.preserve (bundle p) (tables p) (binds p)

/-- Read and write constraints on this tier force the reserve shift. -/
theorem shift (t : Bool)
    (ok : ReadZ.shared (Unified.blocks (packet p)) (Unified.reads (packet p)) t = true) :
    (tables p t).σF + 40 = (tables p t).σR :=
  (Nat.add_comm (tables p t).σF 40).trans (Unified.common (packet p) t ok).1.symm

variable (v : TreeCache (input p)) (C : PayShare.Columns)
  {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}

/-- Collect the path, payment, header, range, walk and window checks. The shared checks imply the reserve shift. -/
structure Evidence (p : Packet) (v : TreeCache (input p)) (C : PayShare.Columns)
    (d : ContourParts.Directory) (cc cap : ℕ) (ns : List ℕ) : Prop where
  path : ContourParts.PacketReceipts (input p) d cc ns
  pos : 0 < cap
  ready : Ready (input p) v
  paid : PaySite.Paid (input p) v C
  fixed : PayHeader.fixed (input p)
  sites : Five (input p) (BasisHeader.residual (input p) v)
  packed : ∀ t, BasisZ.check (tables p t) C = true
  extra : ∀ t, Five (input p) (ExtraZ.siteOK (input p).data.e (input p).data.q (tables p t) 40)
  ranges : ∀ t j, PayBranch.Full (bundle p) v t j
  chains : ∀ t, TierWalk.Chain (input p) t d.size cap 0 (TierWalk.startStack (input p) t)
  seed : Complete (input p) PayShard.starts 6
  keys : Complete (input p) key 128
  masks : Complete (input p) mask 96
  work : Unified.Work (packet p)

abbrev columns := C.view (GlobalCheck.payBook (input p).data)

/-- The payment API receives projections of exactly the validated trees and columns. -/
abbrev Joined (d : ContourParts.Directory) (cc cap : ℕ) (ns : List ℕ) :=
  Unified.Receipts (packet p) (cache (input p) v) (table (input p) v) (columns p C) d cc cap ns

theorem header (h : Evidence p v C d cc cap ns) :
    BasisHeader.Checked (input p) v C (tables p) (fun _ => 40) :=
  ⟨h.fixed,h.sites,h.packed,fun t => decide_eq_true (shift p t (h.work.sides t)),h.extra⟩

/-- Recover the original header, rows and payment from the single set of checks. -/
theorem join (h : Evidence p v C d cc cap ns) : Joined p v C d cc cap ns := by
  have hc := receipts (input p) v h.ready
  have hp := (PaySite.paid_iff (input p) v C).mp h.paid
  have ho := ((BasisHeader.checked_iff _ _ _ _ _ h.paid.columns (binds p)).mp
    (header p v C h)).2
  exact ⟨h.path,h.pos,hc,(PayBranch.tiers_iff (bundle p) v).mp ⟨ho,h.ranges,h.chains⟩,
    (PayShare.bridge _ _ _ _ hc).mp hp,h.seed,h.keys,h.masks,h.work⟩

/-- On this representation the additional checks are tree readiness and packed room. -/
theorem exact_iff : Evidence p v C d cc cap ns ↔
    Ready (input p) v ∧ (∀ t, BasisZ.Room (tables p t) C) ∧ Joined p v C d cc cap ns := by
  constructor
  · intro h
    have g := ((BasisHeader.checked_iff _ _ _ _ _ h.paid.columns (binds p)).mp
      (header p v C h)).1
    exact ⟨h.ready,fun t => (g t).1,join p v C h⟩
  rintro ⟨ready,room,j⟩
  have pay := (PaySite.paid_iff (input p) v C).mpr
    ((PayShare.bridge _ _ _ _ j.cache).mpr j.pay)
  have rows := (PayBranch.tiers_iff (bundle p) v).mpr j.rows
  have hdr := (BasisHeader.checked_iff (input p) v C (tables p) (fun _ => 40)
    pay.columns (binds p)).mpr ⟨fun t => ⟨room t,shift p t (j.work.sides t)⟩,rows.header⟩
  exact ⟨j.path,j.pos,ready,pay,hdr.fixed,hdr.sites,hdr.packed,hdr.extra,
    rows.windows,rows.chains,j.seed,j.keys,j.masks,j.work⟩

open StanleyWilf Filter Topology

/-- Feed the recovered rational windows to the basis consumer on the same bundle. -/
theorem endpoint (h : Evidence p v C d cc cap ns) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) := by
  have j := join p v C h
  have ht := (Unified.tiers (packet p) _ j.path j.pos j.cache).mp j.rows
  obtain ⟨rows,ds,ls⟩ := Unified.restore (packet p) ht j.work
  exact BasisPacket.endpoint (bundle p) (tables p) v C (fun _ => 40) (binds p)
    h.path h.pos h.ready h.paid (header p v C h) h.ranges h.chains h.seed h.keys h.masks
    rows ds ls

end Gauge
