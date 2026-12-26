import Growth1324.Upper.Check.Rows.Decode.RowDecoder
import Growth1324.Upper.Check.Rows.Dense.WholeRow
import Growth1324.Upper.Check.Receipts.SourceData

/-! The production packet with its row side read from `Files`, and the tie to `RowLeaf`.

`source F B` is an `Intake.Source`. The graph rows, plan, outputs, labels, copies, row values, the numeric coefficient tables of both
coefficient sheets, the side scalars and the policies come from `F` and the constants of the
layout. `Rest` lists what `F` does not supply. No row test reads any of it.

`tied` and `row_at` are the two premises of `RowLeaf`, proved for all files. They are not
assumed, and they say nothing about whether a row is accepted: `row_word` is an equality of
Booleans. Words that `RowLeaf` computes from its own constants are compared here with the fields
that the packet states in ordinary terms. -/

namespace Decode
open Intake Assembly Graph.Binding
open P9Leaf (fld field used)

/-! ### Shapes -/

/-- Rank 14 at 20 columns and rank 12 at 10. All lists are identity lists. -/
def shapeOf (t : Bool) : Shape :=
  ⟨colsOf t,rankOf t,rankOf t+8*colsOf t,extraCount,List.range (colsOf t),
    List.range (rankOf t+8*colsOf t),List.range (rankOf t+8*colsOf t)⟩

theorem shape_valid : ∀ t, (shapeOf t).valid = true := by decide +kernel

theorem ranks : (shapeOf false).r = 14 ∧ (shapeOf true).r = 12 ∧
    (shapeOf false).k = 20 ∧ (shapeOf true).k = 10 := ⟨rfl,rfl,rfl,rfl⟩

/-- A shape that was received from outside, with another rank, is refused. -/
theorem shape_pinned (s : Shape) (t : Bool) (h : shapeOK (shapeOf t) s = true) :
    s.r = rankOf t := by
  rw [← ((shapeExact _ _).mp h).1]
  rfl

/-! ### Vectors -/

def vec (w : ℕ) : FreeRound.Vec := fun j => i64 w j.val
def vec64 (f : ℕ → ℕ) : FreeRound.Vec := fun j => two 64 (f j.val)

theorem vec_absent : vec 0 = fun _ => 0 := funext fun j => i64_absent j.val

theorem unit_vec : vec unitW = Coefficient.unitRow :=
  funext fun j => (by decide +kernel : ∀ j : Fin 26, vec unitW j = Coefficient.unitRow j) j

/-! ### What the row files do not supply -/

/-- One tier: the folded header, site data and expansion products. -/
structure RestTier (s : Shape) where
  pack : Folded.Order.Plan
  X : Signed.Reserve 16796 → Lane s.r s.k → ℤ
  word : Fin 16796 → ℕ
  w : ℕ
  row : Fin (16796*8) → RowSource.Row s.m sheetShift
  basisX : Fin 8 → Fin s.l → Fin 16796 → ℤ
  basisY : Fin 8 → Fin s.l → Fin 16796 → ℤ

/-- `blocks` is `blocks.i32`. The gauges of the copies in `move` are replaced. -/
structure Rest where
  tier : (t : Bool) → RestTier (shapeOf t)
  q : ExactGap.Weights
  gauge : Contour.State → ℕ
  features : Fin 16796 → List ℕ
  tree : Folded.Order.Tree
  h : Graph.Word → ℤ
  tags : Graph.Word → List ℕ
  freeGauge : Graph.Word → ℤ
  free : FreeRound.MapF
  blocks : ℕ → Option ℕ
  move : Unified.Move

noncomputable section

/-! ### Graph, plan and copies -/

variable (F : Files) (B : Rest)

def plan : Mask.Plan :=
  ⟨fun b => useE (edge F b),fun b => tierE (edge F b),fun b => uscE (edge F b),
    fun l => labcAt F l⟩

/-- At b ≥ 392348 return none. Below that bound a missing edge record decodes as eight zero codes. -/
def rowsD (b : ℕ) : Option (List ℤ) :=
  if b < 392348 then some (List.ofFn fun s : Fin 8 => codeE (edge F b) s.val) else none

/-- A label copy is always `none`, as in the layout. -/
def copies : CopiesInt :=
  ⟨fun q s => if copied F q s = true then some (vec (copyW F q s)) else none,fun _ => none⟩

/-! ### Rows and tiers -/

def rowData (b : ℕ) (t : Bool) : RowData (shapeOf t) where
  X := fun c => i64 (readW F b c.1.val) c.2.val
  G := gaugeZ F b
  B := fun l => i64 (readW F b (l.val/6)) (20+l.val%6)
  coarse := tierE (edge F b)
  code := fun s => codeE (edge F b) s.val

/-- Output row `j` of slot `s`, column `c`. -/
def tableZ (t : Bool) (a c : Col (colsOf t)) : ℤ :=
  two 64 (tableU F t a.1.val a.2.val (c.1.val*colsOf t+c.2.val))
def constZ (t : Bool) (s : Fin 8) : FreeRound.Vec := vec64 (constU F t s.val)
def extraZ (s : Fin 8) (l : Fin 48) : FreeRound.Vec := vec64 (extraU F s.val l.val)
def extraF (s : Fin 8) (l : Fin 48) : FreeRound.Vec :=
  fun i => if l.val/6 = s.val ∧ i.val = 20+l.val%6 then 1 else 0

def sheet (t : Bool) (b : RestTier (shapeOf t)) : SheetData (shapeOf t) where
  pack := b.pack
  A := tableZ F t
  H := fun i c => gaugeH F t i.val (c.1.val*colsOf t+c.2.val)
  Z := fun i c => gaugeY F t i.val (c.1.val*colsOf t+c.2.val)
  a := fun c => gaugeS F t (c.1.val*colsOf t+c.2.val)
  dual := fun c => gaugeE F t (c.1.val*colsOf t+c.2.val)
  z := 40
  X := b.X
  word := b.word
  t := sheetShift
  w := b.w
  c := constZ F t
  row := b.row
  basis := ⟨0,40,2^42,2^100,extraF,extraZ F,b.basisX,b.basisY⟩

/-- `C` packs the columns of each output slot, `readC` those of each read, `H` those of the
square test. The caps are images of natural numbers. -/
def side (t : Bool) : SideData (shapeOf t) where
  r := rowShift
  g := 40
  a := 40
  h := readShift
  inv := fun i => if h : i.val < colsOf t then some ⟨i.val,h⟩ else none
  t := rowDigit
  wc := (valueCap : ℕ)
  cap := fun _ => (valueCap : ℕ)
  C := fun s => Sum.elim
    (fun c => BlockZ.word rowDigit fun i =>
      if h : i.val < colsOf t then tableZ F t (s,⟨i.val,h⟩) c else 0)
    (Sum.elim (fun _ => BlockZ.word rowDigit (constZ F t s))
      fun l => BlockZ.word rowDigit (extraZ F s l))
  u := squareScale
  b := squareRoom
  H := fun c => mirrorH F t (c.1.val*colsOf t+c.2.val)
  readT := readDigit
  readW := (valueCap : ℕ)
  readC := fun s => Sum.elim (fun j => readX s.val j.val) (fun l => readB s.val l.val)
  mode := true

/-! ### The source -/

def source : Intake.Source where
  n := 16796
  shapes := shapeOf
  data := fun t => sheet F t (B.tier t)
  sides := side F
  q := B.q
  gauge := B.gauge
  features := B.features
  tree := B.tree
  h := B.h
  out := fun q s => vec (outW F q s)
  label := fun l => vec (labelW F l)
  tags := B.tags
  freeGauge := B.freeGauge
  free := B.free
  d := ⟨B.blocks,rowsD F⟩
  p := plan F
  strict := false
  u := copies F
  values := fun i => rowData F i.val (tierE (edge F i.val))
  policy := fun t => ⟨colsOf t,(policyOffset : ℕ)⟩
  move := { B.move with dest := fun q s => copyG F q s, label := fun _ => 0 }

theorem index_ok : (source F B).indexOK = true := decide_eq_true ⟨rfl,shape_valid⟩

abbrev gaugePacket : Gauge.Packet := (source F B).gaugePacket (index_ok F B)
abbrev input : Sharded.Input := Gauge.input (gaugePacket F B)
abbrev blocks : BlockZ.PlanZ (input F B) := Unified.blocks (Gauge.packet (gaugePacket F B))
abbrev reads : ReadZ.PlanR (blocks F B) := Unified.reads (Gauge.packet (gaugePacket F B))

/-! ### The tie of the tiers -/

theorem col_lt {k : ℕ} (c : Col k) : c.1.val*k+c.2.val < 8*k := by
  have a := c.1.isLt
  have b := c.2.isLt
  calc
    c.1.val*k+c.2.val < c.1.val*k+k := Nat.add_lt_add_left b _
    _ = (c.1.val+1)*k := (Nat.succ_mul _ _).symm
    _ ≤ 8*k := Nat.mul_le_mul_right k a

/-- **Both tiers, for all files.** -/
theorem tied (t : Bool) :
    RowLeaf.Tied (tierOf F t) ((input F B).data.tiers t) ((blocks F B).data t)
      ((reads F B).layout t) ((blocks F B).constants t) ((reads F B).words t)
      ((input F B).policy t) where
  k := rfl
  l := rfl
  w := rfl
  off := rfl
  r := rfl
  t := rfl
  cap := rfl
  cx := fun _ => rfl
  cg := rfl
  cb := fun _ => rfl
  u := rfl
  h := rfl
  m := rfl
  rank := (by decide : ∀ t, 0 < rankOf t) t
  e := rfl
  a := fun _ => rfl
  H := fun _ => rfl
  sh := rfl
  tv := rfl
  cv := rfl
  absent := (by decide +kernel : 2^58 < 2^(64-1))
  Vx := fun _ _ => rfl
  Vb := fun _ _ => rfl
  inv := fun _ => rfl
  A := fun s j c => (a_fld (F := F) t s.val j.val (col_lt c)).symm
  c := fun s i => (c_fld (F := F) t s.val i.isLt).symm
  R := fun s l i => (r_fld (F := F) t s.val l.val i.isLt).symm

/-! ### The tie of the rows -/

/-- **Every stored vector.** A present vector is its biased word, also when it is zero. The
word for `none` is 0. A present vector with all 26 fields equal to `-2^63` also has word 0. -/
theorem table : RowLeaf.Table (rowsOf F) 64 (GlobalCheck.payBook (input F B).data)
    (input F B).data.p (input F B).data.u where
  up := fun _ => rfl
  out := fun q s hs j => by
    have a : (8*q+s)/8 = q := by omega
    have b : (8*q+s)%8 = s := by omega
    change i64 (outW F q s) j.val = fld 64 (bias (outW F ((8*q+s)/8) ((8*q+s)%8))) j.val
    rw [a,b,bias_fld _ j.isLt]
  label := fun l j => (bias_fld (labelW F l) j.isLt).symm
  copy := fun q s hs => by
    have a : (8*q+s)/8 = q := by omega
    have b : (8*q+s)%8 = s := by omega
    change RowLeaf.Stored 64 (cond (copied F ((8*q+s)/8) ((8*q+s)%8))
        (bias (copyW F ((8*q+s)/8) ((8*q+s)%8))) 0)
      (if copied F q s = true then some (vec (copyW F q s)) else none)
    rw [a,b]
    cases copied F q s with
    | true => exact .inl (congrArg some (funext fun j => (bias_fld _ j.isLt).symm))
    | false => exact .inr ⟨rfl,rfl⟩
  tag := fun _ => .inr ⟨rfl,rfl⟩

variable {S : KeyPack.Store}

/-- **One row, for all files.** The store is any table whose row word is the decoded one. -/
theorem row_at (i : BatchZ.Addr) (hS : S.row i.val = rowWord F i.val) :
    RowLeaf.At (reads F B) S (sizeOf (tierE (edge F i.val))) (rowsOf F) i := by
  refine RowLeaf.At.of_table i (table F B) ⟨fun c => ?_,rfl,fun l => ?_⟩ hS.symm rfl
    fun _ => rfl
  · dsimp only [rowsOf]
    exact (x_fld (F := F) (b := i.val) c.1.isLt c.2.isLt).symm
  · dsimp only [rowsOf]
    exact (b_fld (F := F) (b := i.val) l.isLt).symm

/-- **For matching graph words and a use mask below 256, the production and light tests agree.** An equality of
Booleans, so refusals carry over too. The mode is packed and no tie is assumed. -/
theorem row_word (i : BatchZ.Addr) (hS : S.row i.val = rowWord F i.val)
    (byte : useE (edge F i.val) < 256) :
    BatchZ.batchWord (reads F B) S (tierE (edge F i.val)) [i] =
      RowLeaf.row (tierOf F) (rowsOf F) i.val :=
  RowLeaf.batch_tiers (T := tierOf F) (fun t => tied F B t) (fun _ => rfl)
    (row_at F B i hS) byte

/-- The coarse tier: rank 12, ten columns a slot. -/
theorem coarse_word (i : BatchZ.Addr) (hS : S.row i.val = rowWord F i.val)
    (up : tierE (edge F i.val) = true) (byte : useE (edge F i.val) < 256) :
    BatchZ.batchWord (reads F B) S true [i] =
      (RowLeaf.before (tierOf F true) (rowsOf F) i.val (rowWord F i.val) &&
        RowLeaf.packed (sizeOf true) (lanesOf true)
          (RowLeaf.rowOf (tierOf F true) (rowsOf F) i.val)) := by
  have r := row_at F B i hS
  rw [up] at r
  rw [RowLeaf.batch_row (tied F B true) rfl up r byte,
    RowLeaf.packed_eq_signed (lanes_fit true) _ (RowLeaf.slots_len _ _ _)]
  rfl

/-- The fine tier: rank 14, twenty columns a slot. -/
theorem fine_word (i : BatchZ.Addr) (hS : S.row i.val = rowWord F i.val)
    (up : tierE (edge F i.val) = false) (byte : useE (edge F i.val) < 256) :
    BatchZ.batchWord (reads F B) S false [i] =
      (RowLeaf.before (tierOf F false) (rowsOf F) i.val (rowWord F i.val) &&
        RowLeaf.packed (sizeOf false) (lanesOf false)
          (RowLeaf.rowOf (tierOf F false) (rowsOf F) i.val)) := by
  have r := row_at F B i hS
  rw [up] at r
  rw [RowLeaf.batch_row (tied F B false) rfl up r byte,
    RowLeaf.packed_eq_signed (lanes_fit false) _ (RowLeaf.slots_len _ _ _)]
  rfl

/-- **What a shard proves about the packet.** `rowOK` is evaluated on decoded words only. -/
theorem row_ok (i : BatchZ.Addr) (hS : S.row i.val = rowWord F i.val)
    (ok : rowOK F i.val = true) :
    BatchZ.batchWord (reads F B) S (tierE (edge F i.val)) [i] = true ∧
      useE (edge F i.val) ≠ 0 := by
  rw [rowOK,force_eq,force_eq,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact RowLeaf.batch_of_leaf (tied F B _) rfl rfl (row_at F B i hS) ok.2.1 ok.2.2
end

end Decode
