import Growth1324.Upper.Check.Rows.Decode.LocalRows
import Growth1324.Upper.Check.Rows.Copies.Shared.TableReaders

/-! The copy test of a whole block, on raw words. Core Lean only.

A copy record holds its gauge and 26 fields. The columns of the copy norm and all other
constants are formed once and handed on, so that a slot costs two record reads, 26 field tests
and ten products. Presence of every record is asked for before any arithmetic. -/
namespace SharedRead
open P9Leaf Decode
noncomputable section

/-- `0 ≤ d < 2^40` -/
def tick (d : Int) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun n => Nat.blt n (Nat.pow 2 40)) (fun _ => false) d

/-- Field `j` of the copy `w` of output `v` with gauge `g`. The word `u` is the copy vector.
Field 0 and the last six round up, fields 1 to 9 are equal, fields 10 to 19 are zero. -/
def cell (u v w g j : Nat) : Bool :=
  cond (or (Nat.beq j 0) (Nat.ble 20 j))
    (tick (Int.sub (Int.mul (Int.sub (i64 w j) (i64 v j)) (Int.ofNat (Nat.pow 2 40)))
      (Int.mul (Int.ofNat g) (i64 u j))))
    (cond (Nat.blt j 10) (Nat.beq (field 64 w j) (field 64 v j)) (Nat.beq (field 64 w j) 0))

/-- The packed image of the fields 10 to 19. Columns are stored with the offset `o`. -/
def image (c : List Nat) (o v : Nat) : Int :=
  sumZ (fun j => Int.mul (i64 v (Nat.add 10 j)) (Int.subNatNat (nth c j) o)) 10

/-- The square test: one product, one mask. `k` is the shift with the scale of the gauge. -/
def ball (c : List Nat) (o b top k v g : Nat) : Bool :=
  force (Int.natAbs (image c o v)) fun a =>
    Nat.beq (Nat.land (Nat.sub (Nat.add (Nat.mul (Nat.mul g g) k) b) (Nat.mul a a)) top) top

/-- One output `v` against one copy record `r`. -/
def light (c : List Nat) (o b top k u v r : Nat) : Bool :=
  force v fun v => force (field 64 r 0) fun g => force (Nat.shiftRight r 64) fun w =>
    and (Nat.blt g (Nat.pow 2 59)) (and (each (cell u v w g) 26) (ball c o b top k v g))

/-- Block `b`: every slot that is asked for has an output record and a copy record that agree. -/
def asked (F : Files) (ks : Nat → List Nat) (c : List Nat) (o l top k u b : Nat) : Bool :=
  force b fun b => and (has F ks 0 b) (force (copyE (edge F b)) fun m =>
    each (fun s => cond (used m s)
      (and (and (hasOut F ks b s) (hasCopy F ks b s))
        (light c o l top k u (outW F b s) (copyR F b s))) true) 8)

/-- Column `j` of the copy norm from the 110 records `d`, with offsets. -/
def columnM (d j : Nat) : Nat := join 320 (fun i => laneM d (fold 20 i) j) 40

/-- The constants, formed once. -/
def withConstants (F : Files) (f : List Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  force (Nat.shiftRight (F.maps.chunk 41) 9728) fun d =>
  force (join 320 (fun _ => mid) 40) fun o =>
  force (join 320 (fun _ => Nat.pow 2 319) 79) fun l =>
  force (Nat.pow 2 12799) fun top =>
  force (Nat.pow 2 12561) fun k =>
  force (Decode.join 64 (embed F 32112) 26) fun u =>
    listed (columnM d) (fun c => f c o l top k u) 10

/-- Blocks `a` to `a+n-1`. -/
def piece (F : Files) (ks : Nat → List Nat) (a n : Nat) : Bool :=
  withConstants F fun c o l top k u => each (fun j => asked F ks c o l top k u (Nat.add a j)) n

/-- How many slots of blocks `a` to `a+n-1` are asked for. -/
def count (F : Files) (a n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i t => force (copyE (edge F (Nat.add a i))) fun m =>
    Nat.add t (low m 8)) n

/-! ### Labels -/

/-- Labels `a` to `a+n-1` are stored and unmarked. -/
def quiet (F : Files) (ks : Nat → List Nat) (a n : Nat) : Bool :=
  each (fun i => and (has F ks 7 (Nat.add a i)) (Bool.not (labcAt F (Nat.add a i)))) n

end
end SharedRead
