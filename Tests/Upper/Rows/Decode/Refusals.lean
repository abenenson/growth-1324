import Tests.Upper.Rows.Decode.AcceptedRows

/-! Refusals. Each starts from the accepted rows of `Tests.Upper.Rows.Decode.AcceptedRows` and changes
one thing in the bytes, in the readers or in a constant. No number comes from the certificate. -/
namespace Decode.Controls
set_option Elab.async false
set_option maxRecDepth 100000
open P9Leaf (each field fld used nth sumZ)

noncomputable section

/-! ### Parts of the row test -/

/-- The arithmetic of row `b` with its tables as numerals, without `served`. -/
def sums (F : Files) (b : Nat) : Bool :=
  leafRow (tierE (edge F b)) (tablesL (tierE (edge F b))) (rowsOf F) b
/-- The same under other readers. -/
def sumsAt (R : RowLeaf.Rows) (b : Nat) : Bool := leafRow (R.up b) (tablesL (R.up b)) R b
/-- The eight reads alone. -/
def readsAt (R : RowLeaf.Rows) (b : Nat) : Bool :=
  each (fun s => RowLeaf.readOne (tierWith (R.up b) (tablesL (R.up b))) R (R.up b) (R.x b) (R.b b) s
    (RowLeaf.code (R.row b) s)) 8

/-- Add `v` at bit `a` of chunk `k`. -/
def plus (f : File) (k a v : Nat) : File :=
  ⟨f.n,f.per,fun i => cond (Nat.beq i k) (Nat.add (f.chunk i) (Nat.mul v (Nat.pow 2 a))) (f.chunk i)⟩
def minus (f : File) (k a v : Nat) : File :=
  ⟨f.n,f.per,fun i => cond (Nat.beq i k) (Nat.sub (f.chunk i) (Nat.mul v (Nat.pow 2 a))) (f.chunk i)⟩

/-- Unchanged, both rows pass each part. -/
theorem unchanged : sums sample 4 = true ∧ sums sample 5 = true ∧
    readsAt (rowsOf sample) 4 = true ∧ readsAt (rowsOf sample) 5 = true ∧
    served sample 4 = true ∧ served sample 5 = true := by decide +kernel

/-! ### Misordered indexes -/

/-- The first output record of row 2 one too high. -/
def late : Files := { sample with start := plus sample.start 0 64 1 }
theorem start_misordered : sums late 4 = false ∧ sums late 5 = false ∧
    law late 1 = false ∧ law late 2 = false := by decide +kernel

/-- The first copy record of row 3 one too low, so it aliases the last copy of row 0. -/
def early : Files := { sample with cstart := minus sample.cstart 0 96 1 }
theorem cstart_aliased : copyR early 3 0 = copyR early 0 7 ∧ sums early 4 = false ∧
    law early 2 = false ∧ law early 3 = false := by decide +kernel

/-! ### Aliased records -/

/-- Slot numbers used as record numbers, for rows with unused slots. -/
def flat : RowLeaf.Rows := { rowsOf sample with
  out := fun a => bias (sample.out.get outBytes (Nat.add (startAt sample (Nat.div a 8)) (Nat.mod a 8))) }
theorem slot_aliased : flat.out (8*0+6) ≠ (rowsOf sample).out (8*0+6) ∧
    readsAt flat 5 = false := by decide +kernel

/-- Copies read with their gauge as field 0. -/
def gauged : Files := { sample with copy :=
  ⟨sample.copy.n,sample.copy.per,fun k => Nat.mul (sample.copy.chunk k) (Nat.pow 2 64)⟩ }
theorem gauge_aliased : sums gauged 4 = false := by decide +kernel

/-- Labels one record too far, as if label 0 were stored. -/
def shifted : RowLeaf.Rows := { rowsOf sample with
  label := fun l => bias (sample.label.get labelBytes l) }
theorem label_aliased : readsAt shifted 5 = false ∧
    labelW sample 0 = unitW ∧ labelW sample 0 ≠ labelW sample 1 := by decide +kernel

/-! ### Missing reads -/

/-- Row 0 without the copy mark of slot 7. Row 4 reads that copy. -/
def uncopied : Files := { sample with edge := minus sample.edge 0 64 128 }
theorem copy_missing : copied uncopied 0 7 = false ∧ (rowsOf uncopied).copy 7 = 0 ∧
    served uncopied 4 = false ∧ readsAt (rowsOf uncopied) 4 = false := by decide +kernel

/-- The same reads pass if a missing copy is stored as the zero vector. So the word 0 carries
the refusal. -/
def blurred : RowLeaf.Rows := { rowsOf uncopied with
  copy := fun a => bias (copyW uncopied (Nat.div a 8) (Nat.mod a 8)) }
theorem zero_is_not_missing : readsAt blurred 4 = true := by decide +kernel

/-- Row 4 with label 1 as its first read. The label is stored, but not for a coarse row. -/
def labelled : Files := { sample with edge := plus sample.edge 2 96 (2^32-1-25) }
theorem coarse_label : codeE (edge labelled 4) 0 = -1 ∧ served labelled 4 = false ∧
    readsAt (rowsOf labelled) 4 = false := by decide +kernel

/-- A coarse row may read the unit only if label 0 is marked. A fine row needs no mark. -/
def unmarked : Files := { sample with labc := ⟨1,1,fun _ => 0⟩ }
theorem unit_unmarked : served unmarked 4 = false ∧ served unmarked 5 = true := by decide +kernel

/-! ### Missing headers -/

/-- Only the first `n` headers. -/
def cut (n : Nat) : Files := { sample with edge := ⟨n,2,sample.edge.chunk⟩ }
/-- The header of row 2 is blank. Its records are still in the output file. Row 2 is coarse, and
rows 4 and 5 both read its slot 2. -/
def blank : Files := { sample with edge :=
  ⟨6,2,fun k => cond (Nat.beq k 1) (Nat.mul (field 352 (sample.edge.chunk 1) 1) (Nat.pow 2 352))
    (sample.edge.chunk k)⟩ }

/-- Both the blank and the missing header give a false tier bit and fail the header test. -/
theorem header_default : tierE (edge blank 2) = false ∧ tierE (edge (cut 5) 5) = false ∧
    header blank 2 = false ∧ header (cut 5) 5 = false := by decide +kernel

/-- The fault to be excluded: only the tier of the foreign header is lost and its record is still
found. The arithmetic of a fine reader accepts, because `false` is the default. -/
def tierless : RowLeaf.Rows := { rowsOf sample with
  up := fun b => cond (Nat.beq b 2) false (tierE (edge sample b)) }
theorem default_accepted : tierE (edge sample 2) = true ∧ tierless.up 2 = false ∧
    sumsAt tierless 5 = true := by decide +kernel

/-- `served` refuses both readers of row 2. -/
theorem header_missing_refused : served blank 5 = false ∧ served blank 4 = false ∧
    rowOK blank 5 = false ∧ rowOK blank 4 = false := by decide +kernel

/-- Row 5 is past the end of a shorter header file. -/
theorem header_cut : served (cut 5) 5 = false ∧ served (cut 5) 4 = true := by decide +kernel

/-! ### Missing chunks -/

/-- Removing a required chunk from each of three lists makes the coverage test fail. -/
theorem chunk_missing : covers sample coarseKs 4 = true ∧
    covers sample (fun i => cond (Nat.beq i 3) [1,2,4,6] (coarseKs i)) 4 = false ∧
    covers sample (fun i => cond (Nat.beq i 0) [1,2] (coarseKs i)) 4 = false ∧
    covers sample (fun i => cond (Nat.beq i 6) [0] (fineKs i)) 5 = false := by decide +kernel

/-- A shard states the tier of its rows. -/
theorem tier_swapped : shardRow sample coarseKs false (tablesL false) 4 = false ∧
    shardRow sample fineKs true (tablesL true) 5 = false := by decide +kernel

/-! ### Masks and codes -/

/-- 511 has the eight slots of 255 and one bit more. The row fails `sums`, `served` and `law`. -/
def wide : Files := { sample with edge := plus sample.edge 2 (352+32) 256 }
theorem use_wide : useE (edge wide 5) = 511 ∧ served wide 5 = false ∧ law wide 5 = false ∧
    sums wide 5 = false := by decide +kernel
/-- 259 is 3 modulo 256. -/
def odd : Files := { sample with edge := plus sample.edge 2 (352+32) 4 }
theorem use_259 : useE (edge odd 5) = 259 ∧ served odd 5 = false ∧ sums odd 5 = false := by
  decide +kernel
def idle : Files := { sample with edge := minus sample.edge 2 (352+32) 255 }
theorem use_zero : useE (edge idle 5) = 0 ∧ served idle 5 = false ∧ sums idle 5 = false := by
  decide +kernel

/-- One below the last label, in place of label 3. The largest code is slot 7 of the last row. -/
def under : Files := { sample with edge := minus sample.edge 2 (352+288) 6916 }
theorem codes_out : codeE (edge under 5) 6 = -6919 ∧ law under 5 = false ∧
    served under 5 = false ∧
    codeIn 3138784 = true ∧ codeIn 3138785 = false ∧ codeIn (-6918) = true := by decide +kernel

/-! ### Rounding -/

/-- Field 0 of slot 0 of row 4, one higher and one lower. Record 24 is record 4 of chunk 4. -/
theorem output_off : sums { sample with out := plus sample.out 4 6656 1 } 4 = false ∧
    sums { sample with out := minus sample.out 4 6656 1 } 4 = false := by decide +kernel
/-- A pinned field, field 10. The leaf wants an exact zero. -/
theorem pinned_off : sums { sample with out := plus sample.out 4 (6656+640) 1 } 4 = false := by
  decide +kernel

/-! ### Rank, norm and scalars -/

/-- Column `c` of the norm over its first `r` rows only. -/
def shortH (t : Bool) (r c : Nat) : Int :=
  sumZ (fun i => Int.mul (gaugeH sample t i c) (Int.ofNat (Nat.add (Nat.pow 2 (Nat.mul 320 i))
    (Nat.pow 2 (Nat.mul 320 (Nat.sub (Nat.pred (Nat.mul 2 r)) i)))))) r
def full (t : Bool) (b g : Nat) : Bool :=
  RowLeaf.norm (tierWith t (tablesL t)) (xWord sample b) (Int.ofNat g) (bWord sample b)
def short (t : Bool) (b g : Nat) : Bool :=
  RowLeaf.norm { tierWith t (tablesL t) with
    m := Nat.sub (rankOf t) 2, H := shortH t (Nat.sub (rankOf t) 2) }
    (xWord sample b) (Int.ofNat g) (bWord sample b)

/-- The least gauge passes and one less does not. -/
theorem norm_edge : full true 4 coarseLeast = true ∧ full true 4 (coarseLeast-1) = false ∧
    full false 5 fineLeast = true ∧ full false 5 (fineLeast-1) = false := by decide +kernel
/-- Two rows short, a smaller gauge passes. The right rank refuses it: 14 fine, 12 coarse. -/
theorem fine_rank : short false 5 fineShort = true ∧ full false 5 fineShort = false := by
  decide +kernel
theorem coarse_rank : short true 4 coarseShort = true ∧ full true 4 coarseShort = false := by
  decide +kernel

/-- The offsets and the shift of the test packet. -/
theorem scalars_off :
    RowLeaf.leaf { sizeOf true with off := 5 } (lanesOf true)
      (RowLeaf.rowOf (tierWith true (tablesL true)) (rowsOf sample) 4) = false ∧
    RowLeaf.leaf { sizeOf false with off := 3 } (lanesOf false)
      (RowLeaf.rowOf (tierWith false (tablesL false)) (rowsOf sample) 5) = false ∧
    RowLeaf.leaf { sizeOf true with r := 59 } (lanesOf true)
      (RowLeaf.rowOf (tierWith true (tablesL true)) (rowsOf sample) 4) = false := by
  decide +kernel

/-- No lanes, or too few for the columns. -/
theorem lanes_off : (∀ t, RowLeaf.fitsLanes (sizeOf t) ⟨0,54,2,13⟩ = false ∧
      RowLeaf.fitsLanes (sizeOf t) ⟨3,0,2,13⟩ = false ∧
      RowLeaf.fitsLanes (sizeOf t) ⟨3,54,2,0⟩ = false) ∧
    RowLeaf.fitsLanes (sizeOf false) (lanesOf true) = false := by decide +kernel

/-! ### Ends of files -/

/-- Junk after the last record is not read. -/
theorem junk_unread : field 1728 (sample.copy.chunk 2) 2 ≠ 0 ∧ sample.copy.get copyBytes 8 = 0 ∧
    field 1664 (sample.label.chunk 1) 1 ≠ 0 ∧ sample.label.get labelBytes 3 = 0 := by
  decide +kernel

/-- The decoded coarse coefficients fail the coarse comparison against the fine table. -/
theorem tables_swapped : alike true (tablesOf sample true) (tablesL false) = false := by
  decide +kernel
end

#print axioms unchanged
#print axioms start_misordered
#print axioms cstart_aliased
#print axioms slot_aliased
#print axioms gauge_aliased
#print axioms label_aliased
#print axioms copy_missing
#print axioms zero_is_not_missing
#print axioms coarse_label
#print axioms unit_unmarked
#print axioms header_default
#print axioms default_accepted
#print axioms header_missing_refused
#print axioms header_cut
#print axioms chunk_missing
#print axioms tier_swapped
#print axioms use_wide
#print axioms use_259
#print axioms use_zero
#print axioms codes_out
#print axioms output_off
#print axioms pinned_off
#print axioms norm_edge
#print axioms fine_rank
#print axioms coarse_rank
#print axioms scalars_off
#print axioms lanes_off
#print axioms junk_unread
#print axioms tables_swapped
end Decode.Controls
