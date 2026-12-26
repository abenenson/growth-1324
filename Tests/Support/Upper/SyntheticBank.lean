import Growth1324.Upper.Check.Production.Premises.FeatureEvidence

/-! A small synthetic bank, read through `source`.

The tables use formulas of their addresses. Many wrong reads change the value, but some
addresses coincide in value, including row 0 of H and Z. The expected values were worked out by hand from the
layout. The tables are `Tab.fill` terms, and a read builds only its own path. -/
namespace Base.Toy
open Intake Assembly
open PayTab (Tab)

/-! ### Tables -/

/-- `n` signed 64-bit fields. -/
def signs (n : ℕ) (f : ℕ → ℤ) : ℕ := Packed.digits 64 n fun j => (f j + 2^63).toNat

/-- A signed bank with eight fields in a part. -/
def bank (stride total depth : ℕ) (f : ℕ → ℤ) : TableCodec.Bank :=
  ⟨stride,8,total,2^(stride-1),depth,Tab.fill (fun p =>
    Packed.digits stride 8 fun j => (f (p*8+j) + 2^(stride-1)).toNat) depth 0⟩

/-- Coarse entries of the sheet are shifted by a million. -/
def tier (t : Bool) : TierBank :=
  let k := bif t then 10 else 20
  let m := bif t then 92 else 174
  let e : ℤ := bif t then 1000000 else 0
  { A := Tab.fill (fun i => signs (8*k) fun j => e + 1000*i + j - 7) 8 0
    H := Tab.fill (fun i => signs (8*k) fun j => e + 2000*i + j) 4 0
    Z := Tab.fill (fun i => signs (8*k) fun j => e + 3000*i + j) 4 0
    sigma := signs (8*k) fun j => e + 40 + j
    eta := signs (8*k) fun j => e + 50 + 2*j
    up := bank 64 56 3 fun x => 600 + x
    fold := bank 128 (16796*8*(2*m+1)) 23 fun x => x - 5
    groups := ⟨40,8,16796,0,12,Tab.fill (fun p => Packed.digits 40 8 fun j => 70+(p*8+j)) 12 0⟩
    offsets := 11
    mask := 12
    zero := 13
    root := 14
    weights := Tab.fill (fun x => 5*(x : ℤ)) (Nat.log2 (m*(8*k)) + 1) 0
    rounded := Tab.fill (fun x => ((x : ℤ)+1,-(x : ℤ))) (Nat.log2 (m*(8*k)) + 1) 0
    sideC := Tab.fill (fun x => 3*(x : ℤ)+1) 11 0
    sideH := Tab.fill (fun x => 4*(x : ℤ)+2) (bif t then 7 else 8) 0
    sideDepth := bif t then 7 else 8
    pool := Tab.fill (fun x => 900+(x : ℤ)) 5 0
    ref := Packed.digits 5 (8*(k+48)) fun x => x % 32
    constants := ⟨t,⟨319,bif t then 12 else 14,1,2,3,4⟩,127,39,k,2,5,6,7,8,9⟩ }

/-- Codes `10b-3` to `10b+4`, use `b` and copy use `b+1` modulo 256, coarse when `b` is odd, owner 99. -/
def rowWord (b : ℕ) : ℕ :=
  Packed.digits 22 8 (fun j => 6915+10*b+j) + 2^176*(b%256 + 2^8*((b+1)%256) + 2^16*(b%2)) +
    2^193*99

def joint : Graph.Binding.KeyPack.Joint :=
  Graph.Binding.KeyPack.load (Tab.fill (fun i => i+3) 19 0)
    (Tab.fill (fun a => Packed.digits 22 8 fun r => a+r+1000) 19 0) (Tab.fill rowWord 19 0)

/-- Three states: ten opens, one open and none. -/
def rankOf (x : ℕ) : ℕ := if x = 2047 then 0 else if x = 3 then 1 else if x = 1 then 2 else 3

def toy : Bank where
  packing := layout
  tier := tier
  features := Tab.fill (fun i => (List.range 26).map fun j => 2^42+100*i+j) 15 0
  walks := .leaf ⟨0,Vector.replicate 11 (0,0)⟩
  stateRank := Tab.fill rankOf 20 0
  stateWord := Tab.ofList 0 15 [2047,3,1]
  stateNode := Tab.ofList [] 15 [[1000,2000],[1001,2001],[1002,2002]]
  stateCount := 3
  cc := 256
  cap := 256
  ns := [3]
  tree := ⟨Folded.Order.ao,⟨1000,2000,2002,31,none,none,none,[0,1,2,3,4,5,7]⟩,.nil⟩
  price := Tab.fill (fun i => 10*(i : ℤ)+1) 15 0
  tags := Tab.fill (fun i => [i,i+1]) 15 0
  freeGauge := Tab.fill (fun i => 20*(i : ℤ)+3) 15 0
  tf := Tab.fill (fun j => signs 26 fun i => 100*j+i) 5 0
  vf := signs 26 fun i => 300+i
  wf := Tab.fill (fun j => signs 26 fun i => 400*j+i+7) 3 0
  hf := Tab.fill (fun i => signs 20 fun j => 500*i+j) 5 0
  freeSigma := signs 20 fun j => 700+j
  bf := 2
  joint := joint
  labels := 5
  reserve := bank 64 2688 9 fun x => 9*x-4
  major := bank 104 6449664 20 fun x => 2*x
  copyH := bank 64 100 4 fun x => x+1
  copyS := bank 64 10 1 fun x => 1000+x
  copyG := bank 64 100 4 fun x => 2^30*x
  copyW := bank 64 7 0 fun x => 80+x
  copyC := Tab.fill (fun x => 60+(x : ℤ)) 4 0
  wide := 1
  thin := 2
  phiWide := fun _ => (0,0)
  phiThin := fun _ => (0,0)
  psi := fun _ => (0,0)

def x : Source := source toy
def fine : SheetData (shape false) := x.data false
def coarse : SheetData (shape true) := x.data true
def fineSide : SideData (shape false) := x.sides false
def coarseSide : SideData (shape true) := x.sides true

/-- The intake accepts the bank and yields one packet. -/
theorem built : x.decode.isSome = true ∧ pinned x = true ∧ toy.packing.ok = true :=
  ⟨x.decoded.trans (source_index toy),source_pinned toy _,(Packing.exact _).mpr rfl⟩

/-! ### Values -/

/-- Row 65 and column 47 on the fine tier, row 35 and column 27 on the coarse one. -/
theorem sheets :
    (let c : Col 20 := (3,5); let d : Col 20 := (2,7); fine.A c d) = 65040 ∧
    (let c : Col 20 := (0,0); let d : Col 20 := (0,3); fine.A c d) = -4 ∧
    (let c : Col 10 := (3,5); let d : Col 10 := (2,7); coarse.A c d) = 1035020 ∧
    (let i : Fin 14 := 13; let d : Col 20 := (7,19); fine.H i d) = 26159 ∧
    (let i : Fin 12 := 11; let d : Col 10 := (7,9); coarse.H i d) = 1022079 ∧
    (let i : Fin 14 := 13; let d : Col 20 := (0,0); fine.Z i d) = 39000 ∧
    (let i : Fin 12 := 11; let d : Col 10 := (0,1); coarse.Z i d) = 1033001 ∧
    (let d : Col 20 := (1,0); (fine.a d,fine.dual d)) = (60,90) ∧
    (let d : Col 10 := (1,0); (coarse.a d,coarse.dual d)) = (1000050,1000070) ∧
    (fine.c 3 0,fine.c 3 5,fine.c 3 25) = (621,0,627) := by
  decide +kernel

set_option maxRecDepth 65536 in
/-- Output 37 of the fine record 10, output 4 of the coarse one, and the token word of site 0:
digit 3 of reserve 2, a middle zero and the upward digit. -/
theorem folds :
    (let l : Lane 14 20 := .inr (1,3); fine.X (2,1) l) = 3697 ∧
    (let l : Lane 12 10 := .inl 4; coarse.X (2,1) l) = 1942 ∧
    Packed.valueAt 192 (349*2+3) (2^161) (coarse.word 0) ≠ 696 ∧
    Packed.valueAt 192 (349*2+3) (2^161) (fine.word 0) = 696 ∧
    Packed.valueAt 192 (349*2+175) (2^161) (fine.word 0) = 0 ∧
    Packed.valueAt 192 (349*2+348) (2^161) (fine.word 0) = 867 ∧
    Packed.valueAt 192 (185*2+3) (2^161) (coarse.word 0) = 368 := by
  decide +kernel

theorem plans :
    (fine.pack.a,fine.pack.w,fine.pack.offsets,fine.pack.mask,fine.pack.zero,fine.pack.root) =
      (162,349,11,12,13,14) ∧ (coarse.pack.a,coarse.pack.w) = (162,185) ∧
    fine.pack.bias = 2^161 ∧
    fine.pack.close (Contour.enter Contour.start) toy.tree.head = 70 ∧
    (fine.z,fine.t,fine.w) = (40,30,90) ∧ (coarse.z,coarse.t,coarse.w) = (40,30,90) := by
  decide +kernel

/-- Record 10 is site 1, reserve 2. Its square and `X` give 3697 for fine output 37. -/
theorem rows :
    (fine.row 10).square.fields 37 = 3697 ∧
    dotAt toy.phi (fun p => ((toy.tier false).rounded.get (0,0) 15 p).1) 20 1 2 3 = 1162460 ∧
    (RowSource.cell (fine.row 10).nearest 3).1 = 1162460 ∧
    (RowSource.cell (fine.row 10).dot 3).1 = -1160270 ∧
    (RowSource.cell (fine.row 10).token 3).1 = (2^30-424128020)*3488 ∧
    (RowSource.cell (fine.row 10).value 0).1 = 515280 := by
  decide +kernel

theorem reserves :
    (fine.basis.X 1 (8 : Fin 48) 3,fine.basis.X 0 (8 : Fin 48) 3) = (322,0) ∧
    (let l : Fin 48 := 5; (fine.basis.R 2 l 0,fine.basis.R 2 l 5,fine.basis.R 2 l 20)) =
      (2642,0,2651) ∧
    (fine.basis.F 1 (8 : Fin 48) 22,fine.basis.F 1 (8 : Fin 48) 21) = (1,0) ∧
    fine.basis.Y 1 (2 : Fin 48) 3 = 1679606 ∧ coarse.basis.Y 1 (2 : Fin 48) 3 = 1679606 ∧
    (fine.basis.σF,fine.basis.σR) = (0,40) := by
  decide +kernel

theorem reads :
    (let c : Col 20 := (2,3); fineSide.C 1 (.inl c)) = 757 ∧
    fineSide.C 1 (.inr (.inl ())) = 1108 ∧
    fineSide.C 1 (.inr (.inr (5 : Fin 48))) = 1126 ∧
    coarseSide.C 1 (.inr (.inr (5 : Fin 48))) = 646 ∧
    (let c : Col 20 := (1,2); fineSide.H c) = 90 ∧
    (let c : Col 10 := (1,2); coarseSide.H c) = 50 ∧
    (let j : Fin 20 := 3; fineSide.readC 1 (.inl j)) = 907 ∧
    fineSide.readC 1 (.inr (5 : Fin 48)) = 929 ∧
    coarseSide.readC 1 (.inr (5 : Fin 48)) = 909 ∧
    (fineSide.inv 19).isSome = true ∧ (fineSide.inv 20).isSome = false ∧
    (coarseSide.inv 9).isSome = true ∧ (coarseSide.inv 10).isSome = false ∧
    (fineSide.t,fineSide.u,fineSide.readT,fineSide.mode) = (127,319,127,true) := by
  decide +kernel

/-- The third state is the start. A state without a record gets rank 3, which is no rank. -/
theorem states :
    let s := Contour.enter Contour.start
    (x.q Folded.Order.ao).val = 1000 ∧ (x.q (Contour.advance s)).val = 1001 ∧
    (x.q s).val = 1002 ∧ x.gauge s = 2002 ∧
    ContourParts.hit toy.directory Folded.Order.ao = true ∧
    ContourParts.hit toy.directory (Contour.advance s) = true ∧
    ContourParts.hit toy.directory s = true ∧
    toy.rank (Contour.advance^[2] s) = 3 ∧
    ContourParts.hit toy.directory (Contour.advance^[2] s) = false := by
  decide +kernel

/-- In the graph alphabet `false` opens. The two words of size two are codes 2 and 3. -/
theorem codes :
    x.h [] = 1 ∧ x.h [false,true] = 11 ∧ x.h [false,true,false,true] = 21 ∧
    x.h [false,false,true,true] = 31 ∧ x.tags [false,true] = [1,2] ∧
    x.freeGauge [false,true] = 23 := by
  decide +kernel

theorem free :
    x.free.tf 3 22 = 322 ∧ x.free.vf 5 = 305 ∧ x.free.wf 2 21 = 828 ∧
    x.free.hf 4 6 = 2006 ∧ x.free.sigma 9 = 709 ∧ x.free.bf = 2 := by
  decide +kernel

/-- Addresses 5 and 520197 are bare keys and read `one`. Address 1609 reads its octet. -/
theorem graphs :
    x.d.blocks 5 = some 8 ∧ x.d.blocks 520197 = some 520200 ∧ x.d.blocks 1609 = some 2609 ∧
    x.d.rows 2 = some [17,18,19,20,21,22,23,24] ∧
    x.d.rows 0 = some [-3,-2,-1,0,1,2,3,4] ∧
    (x.p.use 2,x.p.usc 2,x.p.coarse 2,x.p.coarse 3) = (2,3,false,true) ∧
    (x.p.labc 0,x.p.labc 1,x.p.labc 2) = (true,false,true) ∧ x.strict = false := by
  decide +kernel

/-- `H` stacks ten projections over the diagonal. The two factors `z` are one of each kind. -/
theorem moves :
    x.move.m = 20 ∧
    (toy.copyLayout.H 4 12,toy.copyLayout.H 4 5) = (43,0) ∧
    (toy.copyLayout.H 13 13,toy.copyLayout.H 13 14) = (1003,0) ∧
    (toy.copyLayout.V 0,toy.copyLayout.V 21,toy.copyLayout.V 5) = (80,82,0) ∧
    (toy.copyLayout.pick (3 : Fin 10),toy.copyLayout.C (4 : Fin 10)) = (13,64) ∧
    (toy.copyLayout.beta,toy.copyLayout.t,toy.copyLayout.b) = (59,319,2^122) ∧
    (let a : Fin 20 := 2; x.move.z 1 a) = 27/2^40 ∧
    (let a : Fin 20 := 13; x.move.z 1 a) = (2^40*113-36406)/(2^40*1003) := by
  decide +kernel

theorem policies : (x.policy false).width = 20 ∧ (x.policy true).width = 10 ∧
    ∀ t, (x.policy t).offset = 2 := by
  decide +kernel

theorem sites : (x.features 7).length = 26 ∧ toy.phi 7 25 = 725 ∧
    (GlobalCheck.payBook (x.packet (source_index toy))).φ (7 : Fin 16796) 25 = 725 := by
  have e : toy.phi 7 25 = 725 := by decide +kernel
  exact ⟨by decide +kernel,e,(book_phi toy _ 7 25).trans e⟩

end Base.Toy
