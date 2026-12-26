import Growth1324.Upper.Check.Rows.Decode.Bytes
import Growth1324.Upper.Check.Rows.Dense.RowTest

/-! The production decoder of rows. Core Lean only.

`Files` is the integer layout: seven record files and two address indexes. `rowsOf F` and
`tierOf F t` are the words that the row test of `RowLeaf` reads, for all rows and both tiers.
A file with shard data imports this module and nothing heavier.

A field value `f` is a graph code plus 6918, as in `RowLeaf.code`: below 6918 it is label
`6918-f`, at 6918 the unit, above it the slot with address `8*row+slot = f-6919`. -/
namespace Decode
open P9Leaf (force each sumZ field fld used)

/-! ### Constants of the layout -/

def blockCount : Nat := 392348
def labelCount : Nat := 6918
/-- Largest code. It is slot 7 of the last row. -/
def topCode : Nat := 3138784

/-! Record sizes in bytes. -/
def edgeBytes : Nat := 44
def gaugeBytes : Nat := 8
def indexBytes : Nat := 4
def outBytes : Nat := 208
def copyBytes : Nat := 216
def labelBytes : Nat := 208
def mapBytes : Nat := 8

/-! Tiers: `false` is fine, `true` is coarse. -/
def fineRank : Nat := 14
def coarseRank : Nat := 12
def rankOf (t : Bool) : Nat := cond t coarseRank fineRank
def fineCols : Nat := 20
def coarseCols : Nat := 10
def colsOf (t : Bool) : Nat := cond t coarseCols fineCols
def extraCount : Nat := 48

/-! Scalars, the same in both tiers. -/
def policyOffset : Nat := 2
def rowShift : Nat := 39
def readShift : Nat := 0
def rowDigit : Nat := 127
def readDigit : Nat := 127
def squareScale : Nat := 319
def squareRoom : Nat := 2^122
def inputScale : Nat := 40
def sheetShift : Nat := 30
def valueCap : Nat := 2^58

/-! Offsets of the coefficient file, in entries. -/
def mapT (t : Bool) : Nat := cond t 25600 0
def mapV (t : Bool) : Nat := cond t 32056 32000
def mapW : Nat := 32119
def mapG (t : Bool) : Nat := cond t 40056 35256

/-- Field widths. Inputs, outputs and coefficients keep their 64 bits. The extra table gets 70,
so that two lanes hold its sums. -/
def sizeOf (t : Bool) : RowLeaf.Size :=
  ⟨colsOf t,colsOf t,extraCount,policyOffset,rowShift,64,64,64,64,64,70⟩
def lanesOf (t : Bool) : P9Leaf.Lanes := cond t RowLeaf.coarseLanes RowLeaf.fineLanes

theorem lanes_fit : ∀ t, RowLeaf.fitsLanes (sizeOf t) (lanesOf t) = true := by decide +kernel

/-! ### Files -/

/-- `start` and `cstart` count the output and copy records before a block. They have one entry
more than there are blocks in the intended layout. `labc` supplies the label marks, including the unit flag `labcAt F 0`. -/
structure Files where
  edge : File
  gauge : File
  start : File
  out : File
  cstart : File
  copy : File
  label : File
  labc : File
  maps : File

noncomputable section

/-! ### The graph record: coarse, use, usc, code 0 to code 7 -/

def tierE (e : Nat) : Bool := Nat.beq (field 32 e 0) 1
def useE (e : Nat) : Nat := field 32 e 1
def uscE (e : Nat) : Nat := field 32 e 2
/-- The signed code. -/
def codeE (e s : Nat) : Int := i32 e (Nat.add 3 s)
/-- The signed code plus 6918 modulo 2^22. For in-range codes lane_code proves equality without reduction. -/
def laneE (e s : Nat) : Nat := Nat.mod (Nat.add (field 32 e (Nat.add 3 s)) labelCount) (Nat.pow 2 22)

/-- Slots with a copy: used by a fine block and asked for by a coarse one. -/
def copyE (e : Nat) : Nat := cond (tierE e) 0 (Nat.land (useE e) (uscE e))

variable (F : Files)

def edge (b : Nat) : Nat := F.edge.get edgeBytes b
def startAt (b : Nat) : Nat := field 32 (F.start.get indexBytes b) 0
def cstartAt (b : Nat) : Nat := field 32 (F.cstart.get indexBytes b) 0

/-! ### Stored vectors, 26 fields in two's complement -/

/-- An output. A slot that is not used has no record and is the zero vector. -/
def outW (b s : Nat) : Nat :=
  force (useE (edge F b)) fun m =>
    cond (used m s) (F.out.get outBytes (Nat.add (startAt F b) (low m s))) 0

/-- The raw copy record: its gauge, then 26 fields. -/
def copyR (b s : Nat) : Nat :=
  force (copyE (edge F b)) fun m =>
    cond (used m s) (F.copy.get copyBytes (Nat.add (cstartAt F b) (low m s))) 0

def copyG (b s : Nat) : Int := i64 (copyR F b s) 0
/-- The vector of a copy, without its gauge. -/
def copyW (b s : Nat) : Nat := Nat.shiftRight (copyR F b s) 64
def copied (b s : Nat) : Bool := used (copyE (edge F b)) s

/-- `2^40` in field 0. -/
def unitW : Nat := Nat.pow 2 40

/-- Label `l > 0` is record `l-1`. Label 0 is the unit. Without this case it would get the
record of label 1. -/
def labelW (l : Nat) : Nat := cond (Nat.beq l 0) unitW (F.label.get labelBytes (Nat.pred l))

/-! ### What a field value points to -/

def rowAt (f : Nat) : Nat := Nat.div (Nat.sub f 6919) 8
def slotAt (f : Nat) : Nat := Nat.mod (Nat.sub f 6919) 8

/-- A coarse row reads a fine row through its copy. -/
def crosses (c : Bool) (f : Nat) : Bool := and c (Bool.not (tierE (edge F (rowAt f))))

/-- The vector that a row of tier `c` reads at `f`. Zero if there is none. -/
def fetchW (c : Bool) (f : Nat) : Nat :=
  cond (Nat.blt f 6918) (cond c 0 (labelW F (Nat.sub 6918 f)))
    (cond (Nat.beq f 6918) unitW
      (cond (crosses F c f) (copyW F (rowAt f) (slotAt f)) (outW F (rowAt f) (slotAt f))))

/-- Read `s` of row `b`. -/
def readW (b s : Nat) : Nat :=
  force (edge F b) fun e => force (laneE e s) fun f => fetchW F (tierE e) f

def gaugeZ (b : Nat) : Int := i64 (F.gauge.get gaugeBytes b) 0

/-! ### The words of the row test -/

/-- 26 biased fields. -/
def bias (w : Nat) : Nat := lift 64 26 w

/-- The first `k` fields of each read, `k` columns a slot. -/
def xWord (b : Nat) : Nat :=
  force (edge F b) fun e => force (Nat.mul 64 (colsOf (tierE e))) fun S =>
    join S (fun s => Nat.mod (bias (readW F b s)) (Nat.pow 2 S)) 8

/-- Fields 20 to 25 of each read, six columns a slot. -/
def bWord (b : Nat) : Nat :=
  join 384 (fun s => Nat.mod (Nat.shiftRight (bias (readW F b s)) 1280) (Nat.pow 2 384)) 8

/-- The graph word: eight field values of 22 bits. -/
def rowWord (b : Nat) : Nat := force (edge F b) fun e => join 22 (laneE e) 8

/-- **All rows.** An unset copy bit and every label copy give word 0. A vector that
is present and zero is `bias 0`, which is not 0. -/
def rowsOf : RowLeaf.Rows where
  x := xWord F
  g := gaugeZ F
  b := bWord F
  row := rowWord F
  use := fun b => useE (edge F b)
  up := fun b => tierE (edge F b)
  out := fun a => bias (outW F (Nat.div a 8) (Nat.mod a 8))
  copy := fun a => cond (copied F (Nat.div a 8) (Nat.mod a 8))
    (bias (copyW F (Nat.div a 8) (Nat.mod a 8))) 0
  label := fun l => bias (labelW F l)
  tag := fun _ => 0
  width := colsOf

/-! ### Coefficients

A gauge of rank `r` and dimension `d` is `r*d` entries of `H`, `d` of `sigma`, `d` of `eta` and
`r*d` of `Z`. -/

def mapU (a : Nat) : Nat := F.maps.get mapBytes a
def mapZ (a : Nat) : Int := two 64 (mapU F a)

def gaugeH (t : Bool) (i c : Nat) : Int :=
  mapZ F (Nat.add (Nat.add (mapG t) (Nat.mul i (Nat.mul 8 (colsOf t)))) c)
def gaugeS (t : Bool) (c : Nat) : Int :=
  mapZ F (Nat.add (Nat.add (mapG t) (Nat.mul (rankOf t) (Nat.mul 8 (colsOf t)))) c)
def gaugeE (t : Bool) (c : Nat) : Int :=
  mapZ F (Nat.add (Nat.add (mapG t) (Nat.mul (Nat.succ (rankOf t)) (Nat.mul 8 (colsOf t)))) c)
def gaugeY (t : Bool) (i c : Nat) : Int :=
  mapZ F (Nat.add (Nat.add (Nat.add (mapG t)
    (Nat.mul (Nat.add (rankOf t) 2) (Nat.mul 8 (colsOf t))))
    (Nat.mul i (Nat.mul 8 (colsOf t)))) c)

/-- The entry that output row `j` of slot `s` takes from column `c`. -/
def tableU (t : Bool) (s j c : Nat) : Nat :=
  mapU F (Nat.add (Nat.add (mapT t)
    (Nat.mul (Nat.add (Nat.mul s (colsOf t)) j) (Nat.mul 8 (colsOf t)))) c)

/-- Seven entries at coordinates 0 and 20 to 25. -/
def embed (a j : Nat) : Nat :=
  cond (Nat.beq j 0) (mapU F a)
    (cond (Nat.blt j 20) 0 (mapU F (Nat.add a (Nat.sub j 19))))

def constU (t : Bool) (s j : Nat) : Nat := embed F (Nat.add (mapV t) (Nat.mul 7 s)) j
def extraU (s l j : Nat) : Nat :=
  embed F (Nat.add mapW (Nat.mul 7 (Nat.add (Nat.mul 8 l) s))) j

/-- A raw 64-bit field as a field of 70 bits with bias `2^69`. -/
def widen (u : Nat) : Nat :=
  Nat.add (Nat.xor u (Nat.pow 2 63)) (Nat.sub (Nat.pow 2 69) (Nat.pow 2 63))

/-- Column `c` of `H`, written twice: digits `0` to `r-1`, then mirrored. -/
def mirrorH (t : Bool) (c : Nat) : Int :=
  sumZ (fun i => Int.mul (gaugeH F t i c)
    (Int.ofNat (Nat.add (Nat.pow 2 (Nat.mul 320 i))
      (Nat.pow 2 (Nat.mul 320 (Nat.sub (Nat.pred (Nat.mul 2 (rankOf t))) i)))))) (rankOf t)

/-- A read selects its own field. -/
def readX (_ j : Nat) : Int := Int.ofNat (Nat.pow 2 (Nat.mul 128 j))
/-- Extra column `6*s+w` goes to field `20+w` of read `s`. -/
def readB (s l : Nat) : Int :=
  cond (Nat.beq (Nat.div l 6) s)
    (Int.ofNat (Nat.pow 2 (Nat.mul 128 (Nat.add 20 (Nat.mod l 6))))) (Int.ofNat 0)

/-- **Both tiers.** Every cap is a natural number, so a negative cap cannot be written. -/
def tierOf (t : Bool) : RowLeaf.Tier where
  z := sizeOf t
  t := rowDigit
  cap := valueCap
  cx := fun _ => valueCap
  cg := valueCap
  cb := fun _ => valueCap
  u := squareScale
  h := squareRoom
  m := rankOf t
  e := inputScale
  a := gaugeS F t
  H := mirrorH F t
  sh := readShift
  tv := readDigit
  cv := valueCap
  Vx := readX
  Vb := readB
  A := fun s j => lift 64 (Nat.mul 8 (colsOf t)) (join 64 (tableU F t s j) (Nat.mul 8 (colsOf t)))
  c := fun s => bias (join 64 (constU F t s) 26)
  R := fun s l => join 70 (fun j => widen (extraU F s l j)) 26

/-! ### The index tests

`tierE` of a missing header is `false`, so the arithmetic alone takes a missing foreign row for a
fine one. The tests below compare record indexes with file sizes, before any arithmetic. -/

def codeIn (x : Int) : Bool :=
  and (Nat.ble (Int.toNat (Int.neg x)) labelCount) (Nat.ble (Int.toNat x) topCode)

/-- Row `b` lies within the edge file, and its header words are in range. A blank header has no used slot and is refused. -/
def header (b : Nat) : Bool :=
  and (Nat.blt b F.edge.n) (force (edge F b) fun e => and (Nat.ble (field 32 e 0) 1)
    (and (and (Nat.ble 1 (useE e)) (Nat.blt (useE e) 256)) (Nat.blt (uscE e) 256)))

/-- Slot `s` of row `b` is used, and the index of its output record lies within the file. -/
def outStored (b s : Nat) : Bool :=
  and (used (useE (edge F b)) s) (and (Nat.blt b F.start.n)
    (Nat.blt (Nat.add (startAt F b) (low (useE (edge F b)) s)) F.out.n))
/-- It is also asked for by a coarse row, and the index of its copy record lies within the file. -/
def copyStored (b s : Nat) : Bool :=
  and (used (copyE (edge F b)) s) (and (Nat.blt b F.cstart.n)
    (Nat.blt (Nat.add (cstartAt F b) (low (copyE (edge F b)) s)) F.copy.n))

/-- The mark that lets a coarse row end at label `l`. -/
def labcAt (l : Nat) : Bool := Nat.beq (field 32 (F.labc.get indexBytes l) 0) 1

/-- What a row of tier `c` reads at `f` has an index within its file. A coarse row finds no label copy. It may read
the unit if label 0 is marked, which is what the graph test asks. -/
def present (c : Bool) (f : Nat) : Bool :=
  cond (Nat.blt f 6918) (and (Bool.not c) (Nat.ble (Nat.sub 6918 f) F.label.n))
    (cond (Nat.beq f 6918) (or (Bool.not c) (labcAt F 0)) (and (header F (rowAt f))
      (cond (crosses F c f) (copyStored F (rowAt f) (slotAt f))
        (outStored F (rowAt f) (slotAt f)))))

/-- The same for the header, the gauge and the outputs of row `b` itself. A slot that is not used needs no output. -/
def own (b : Nat) : Bool :=
  and (and (header F b) (Nat.blt b F.gauge.n))
    (each (fun s => or (Bool.not (used (useE (edge F b)) s)) (outStored F b s)) 8)

/-- **The index of every record behind row `b` lies within its file,** apart from the mark of label 0, and the codes of the row are in range. -/
def served (b : Nat) : Bool :=
  and (own F b) (force (edge F b) fun e =>
    each (fun s => and (codeIn (codeE e s)) (present F (tierE e) (laneE e s))) 8)

/-- `served`, then both halves of the dense test of row `b`, the second half packed. It follows from
what a shard evaluates. -/
def rowOK (b : Nat) : Bool :=
  force b fun b => and (served F b) (force (edge F b) fun e =>
    and (RowLeaf.before (tierOf F (tierE e)) (rowsOf F) b (rowWord F b))
      (RowLeaf.leaf (sizeOf (tierE e)) (lanesOf (tierE e))
        (RowLeaf.rowOf (tierOf F (tierE e)) (rowsOf F) b)))

/-! ### The law of the raw tables, one row at a time

`use` is positive and below 256, because the consumer ignores every output of a row whose use
word is larger. The codes are in range. The two indexes step by the numbers of used slots and of slots with a copy. -/

def law (b : Nat) : Bool :=
  force (edge F b) fun e =>
    and (Nat.ble (field 32 e 0) 1)
      (and (and (Nat.ble 1 (useE e)) (Nat.blt (useE e) 256))
        (and (Nat.blt (uscE e) 256)
          (and (each (fun s => codeIn (codeE e s)) 8)
            (and (Nat.beq (startAt F (Nat.succ b)) (Nat.add (startAt F b) (low (useE e) 8)))
              (Nat.beq (cstartAt F (Nat.succ b)) (Nat.add (cstartAt F b) (low (copyE e) 8)))))))

/-- The indexes start at zero and end at the sizes of the output file and the copy file. -/
def ends : Bool :=
  and (and (Nat.beq (startAt F 0) 0) (Nat.beq (startAt F blockCount) F.out.n))
    (and (Nat.beq (cstartAt F 0) 0) (Nat.beq (cstartAt F blockCount) F.copy.n))

structure Law (b : Nat) : Prop where
  tier : field 32 (edge F b) 0 ≤ 1
  use : 1 ≤ useE (edge F b) ∧ useE (edge F b) < 256
  usc : uscE (edge F b) < 256
  code : ∀ s, s < 8 → -6918 ≤ codeE (edge F b) s ∧ codeE (edge F b) s ≤ 3138784
  start : startAt F (b+1) = startAt F b + low (useE (edge F b)) 8
  cstart : cstartAt F (b+1) = cstartAt F b + low (copyE (edge F b)) 8

end

variable {F : Files}

theorem codeIn_iff {x : Int} : codeIn x = true ↔ -6918 ≤ x ∧ x ≤ 3138784 := by
  unfold codeIn
  rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq]
  change (-x).toNat ≤ 6918 ∧ x.toNat ≤ 3138784 ↔ _
  omega

structure Header (b : Nat) : Prop where
  stored : b < F.edge.n
  tier : field 32 (edge F b) 0 ≤ 1
  use : 1 ≤ useE (edge F b) ∧ useE (edge F b) < 256
  usc : uscE (edge F b) < 256

theorem header_iff {b : Nat} : header F b = true ↔ Header (F := F) b := by
  rw [header,force_eq]
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq]
  exact ⟨fun ⟨a,t,u,v⟩ => ⟨a,t,u,v⟩,fun h => ⟨h.stored,h.tier,h.use,h.usc⟩⟩

/-- A header past the end or blank is refused, so it cannot pass for a fine row. -/
theorem header_missing {b : Nat} (h : F.edge.n ≤ b ∨ edge F b = 0) : header F b = false := by
  rw [← Bool.not_eq_true,header_iff]
  intro k
  rcases h with h | h
  · exact absurd k.stored (Nat.not_lt.mpr h)
  · have u := k.use.1
    rw [h] at u
    have z : useE 0 = 0 := lane_zero 32 1
    rw [z] at u
    exact absurd u (by decide)

theorem served_iff {b : Nat} : served F b = true ↔ own F b = true ∧ ∀ s, s < 8 →
    codeIn (codeE (edge F b) s) = true ∧
      present F (tierE (edge F b)) (laneE (edge F b) s) = true := by
  rw [served,force_eq]
  simp only [Bool.and_eq_true,each_iff]

theorem rowOK_served {b : Nat} (h : rowOK F b = true) : served F b = true := by
  rw [rowOK,force_eq,Bool.and_eq_true] at h
  exact h.1

/-- A read of another row needs the header of that row. -/
theorem present_need_header {c : Bool} {f : Nat} (far : 6918 < f) (p : present F c f = true) :
    header F (rowAt f) = true := by
  have x : Nat.blt f 6918 = false := by
    rw [← Bool.not_eq_true,Nat.blt_eq]
    omega
  have y : Nat.beq f 6918 = false := by
    rw [← Bool.not_eq_true,Nat.beq_eq]
    omega
  unfold present at p
  rw [x,y,Bool.cond_false,Bool.cond_false,Bool.and_eq_true] at p
  exact p.1

/-- **A row with a missing foreign header is refused,** whatever its arithmetic says. -/
theorem foreign_missing {b s : Nat} (hs : s < 8) (far : 6918 < laneE (edge F b) s)
    (h : F.edge.n ≤ rowAt (laneE (edge F b) s) ∨ edge F (rowAt (laneE (edge F b) s)) = 0) :
    rowOK F b = false := by
  rw [← Bool.not_eq_true]
  intro ok
  have p := present_need_header far ((served_iff.mp (rowOK_served ok)).2 s hs).2
  rw [header_missing h] at p
  exact Bool.false_ne_true p

theorem law_iff {b : Nat} : law F b = true ↔ Law F b := by
  rw [law,force_eq]
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,each_iff,codeIn_iff]
  exact ⟨fun ⟨a,u,v,c,s,t⟩ => ⟨a,u,v,c,s,t⟩,
    fun h => ⟨h.tier,h.use,h.usc,h.code,h.start,h.cstart⟩⟩

section whole
variable (e : ends F = true) (h : ∀ b, b < blockCount → Law F b)
include e h

theorem dense_out : Dense (startAt F) (fun b => useE (edge F b)) blockCount := by
  simp only [ends,Bool.and_eq_true,Nat.beq_eq] at e
  exact ⟨e.1.1,fun b hb => (h b hb).start⟩

theorem dense_copy : Dense (cstartAt F) (fun b => copyE (edge F b)) blockCount := by
  simp only [ends,Bool.and_eq_true,Nat.beq_eq] at e
  exact ⟨e.2.1,fun b hb => (h b hb).cstart⟩

/-- Every used output slot has a record in the file. -/
theorem out_stored {b s : Nat} (hb : b < blockCount) (hs : s < 8)
    (u : used (useE (edge F b)) s = true) :
    startAt F b + low (useE (edge F b)) s < F.out.n := by
  have a := (dense_out e h).inside hb hs u
  simp only [ends,Bool.and_eq_true,Nat.beq_eq] at e
  rw [e.1.2] at a
  exact a

/-- The index of every marked copy lies within the copy file. -/
theorem copy_stored {b s : Nat} (hb : b < blockCount) (hs : s < 8) (u : copied F b s = true) :
    cstartAt F b + low (copyE (edge F b)) s < F.copy.n := by
  have a := (dense_copy e h).inside hb hs u
  simp only [ends,Bool.and_eq_true,Nat.beq_eq] at e
  rw [e.2.2] at a
  exact a
end whole

/-! ### The words, field by field -/

/-- The field value of a code in range. -/
theorem lane_code {e s : Nat} (h : -6918 ≤ codeE e s ∧ codeE e s ≤ 3138784) :
    ((laneE e s : Nat) : Int) = codeE e s + 6918 := by
  have lt : field 32 e (Nat.add 3 s) < 2^32 := lane_lt _ _ _
  have v : codeE e s = two 32 (field 32 e (Nat.add 3 s)) := rfl
  have w : laneE e s = Nat.mod (Nat.add (field 32 e (Nat.add 3 s)) 6918) (Nat.pow 2 22) := by
    unfold laneE labelCount
    rfl
  rw [v] at h ⊢
  rw [w]
  generalize field 32 e (Nat.add 3 s) = u at h lt ⊢
  have a : Nat.mod (Nat.add u 6918) (Nat.pow 2 22) = (u + 6918) % 4194304 := rfl
  rw [two_val (b := 31) lt] at h ⊢
  rw [a]
  by_cases g : u < 2^31
  · rw [ite_eq_left g] at h ⊢
    omega
  · rw [ite_eq_right g] at h ⊢
    omega

theorem lane_small (e s : Nat) : laneE e s < 2^22 := Nat.mod_lt _ (by decide)

theorem row_field {b s : Nat} (hs : s < 8) :
    field 22 (rowWord F b) s = laneE (edge F b) s := by
  rw [rowWord,force_eq]
  exact field_join (fun _ _ => lane_small _ _) hs

theorem row_small (b : Nat) : rowWord F b < 2^176 := by
  rw [rowWord,force_eq]
  exact join_lt (b := 22) (n := 8) fun _ _ => lane_small _ _

theorem read_eq (b s : Nat) :
    readW F b s = fetchW F (tierE (edge F b)) (laneE (edge F b) s) := by
  rw [readW,force_eq,force_eq]

theorem bias_fld (w : Nat) {j : Nat} (hj : j < 26) : fld 64 (bias w) j = i64 w j :=
  fld_lift (by decide) hj w

theorem fld_of_field {b v w i j : Nat} (h : field b v i = field b w j) : fld b v i = fld b w j :=
  congrArg (fun u => Int.subNatNat u (Nat.pow 2 (Nat.pred b))) h

/-- Field `j` of the `a`-th of `n` cut words, read from their concatenation. -/
theorem slice_field {S n a j : Nat} (g : Nat → Nat) (ha : a < n) (w : 64*j + 64 ≤ S) :
    (join S (fun s => Nat.mod (g s) (Nat.pow 2 S)) n >>> (S*a + 64*j)) % 2^64 =
      field 64 (g a) j := by
  have c : field S (join S (fun s => Nat.mod (g s) (Nat.pow 2 S)) n) a =
      Nat.mod (g a) (2^S) :=
    field_join (f := fun s => Nat.mod (g s) (Nat.pow 2 S))
      (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos S)) ha
  rw [← nested w,c]
  exact field_cut w

theorem cols_le (t : Bool) : colsOf t ≤ 20 := by cases t <;> decide

theorem x_fld {b s j : Nat} (hs : s < 8) (hj : j < colsOf (tierE (edge F b))) :
    fld 64 (xWord F b) (s*colsOf (tierE (edge F b))+j) = i64 (readW F b s) j := by
  have k := cols_le (tierE (edge F b))
  rw [← bias_fld (readW F b s) (show j < 26 by omega),xWord,force_eq,force_eq]
  apply fld_of_field
  generalize colsOf (tierE (edge F b)) = n at hj k ⊢
  have a := slice_field (S := 64*n) (fun s => bias (readW F b s)) hs
    (show 64*j + 64 ≤ 64*n by omega)
  have p : 64*n*s + 64*j = 64*(s*n+j) := by
    rw [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm n s]
  rw [p] at a
  exact a

set_option exponentiation.threshold 512 in
theorem b_fld {b l : Nat} (hl : l < 48) :
    fld 64 (bWord F b) l = i64 (readW F b (l/6)) (20+l%6) := by
  have hs : l/6 < 8 := by omega
  rw [← bias_fld (readW F b (l/6)) (show 20+l%6 < 26 by omega)]
  apply fld_of_field
  have a := slice_field (S := 384) (fun s => Nat.shiftRight (bias (readW F b s)) 1280) hs
    (show 64*(l%6) + 64 ≤ 384 by omega)
  have p : 384*(l/6) + 64*(l%6) = 64*l := by omega
  rw [p] at a
  exact Eq.trans a (field_shift 64 _ 20 _)

theorem mapU_lt (a : Nat) : mapU F a < 2^64 := File.get_lt F.maps 8 a

theorem embed_lt (a j : Nat) : embed F a j < 2^64 := by
  unfold embed
  cases Nat.beq j 0 with
  | true => exact mapU_lt _
  | false =>
    cases Nat.blt j 20 with
    | true => exact Nat.two_pow_pos 64
    | false => exact mapU_lt _

theorem a_fld (t : Bool) (s j : Nat) {c : Nat} (hc : c < 8*colsOf t) :
    fld 64 ((tierOf F t).A s j) c = two 64 (tableU F t s j c) := by
  refine (fld_lift (by decide) hc _).trans (congrArg (two 64) ?_)
  exact field_join (fun _ _ => mapU_lt _) hc

theorem c_fld (t : Bool) (s : Nat) {j : Nat} (hj : j < 26) :
    fld 64 ((tierOf F t).c s) j = two 64 (constU F t s j) := by
  refine (bias_fld _ hj).trans (congrArg (two 64) ?_)
  exact field_join (fun _ _ => embed_lt _ _) hj

theorem widen_lt {u : Nat} (h : u < 2^64) : widen u < 2^70 := by
  have a : u ^^^ 2^63 < 2^64 := Nat.xor_lt_two_pow h (by decide)
  have e : widen u = (u ^^^ 2^63) + (2^69 - 2^63) := rfl
  rw [e]
  omega

theorem widen_val (u : Nat) :
    Int.subNatNat (widen u) (Nat.pow 2 (Nat.pred 70)) = two 64 u := by
  have a : widen u = (u ^^^ 2^63) + (2^69 - 2^63) := rfl
  have b : two 64 u = Int.subNatNat (u ^^^ 2^63) (2^63) := rfl
  have c : Nat.pow 2 (Nat.pred 70) = 2^69 := rfl
  rw [a,b,c,Int.subNatNat_eq_coe,Int.subNatNat_eq_coe]
  generalize u ^^^ 2^63 = v
  omega

theorem r_fld (t : Bool) (s l : Nat) {j : Nat} (hj : j < 26) :
    fld 70 ((tierOf F t).R s l) j = two 64 (extraU F s l j) := by
  have e : field 70 (join 70 (fun j => widen (extraU F s l j)) 26) j = widen (extraU F s l j) :=
    field_join (f := fun j => widen (extraU F s l j)) (fun _ _ => widen_lt (embed_lt _ _)) hj
  dsimp only [tierOf]
  unfold fld
  rw [e]
  exact widen_val _

end Decode
