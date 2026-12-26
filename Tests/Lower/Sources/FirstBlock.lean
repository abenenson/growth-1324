module

public import Growth1324.Lower.Finite.Sources.SharedList
public import Growth1324.Lower.Data.Facts.Sources.Part000

/-! # Refusals of the first block

The defects are made in the byte format, with the shared list and the shared discounts.
Place 1 of block 0 is site 1 and place 7 is site 79. Damaged columns are rebuilt whole, so a refusal speaks of a
table and not of a changed test. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.SourceMarks.BlockTest
open Checker (Mark)
open Checker.Direct (Code)

theorem ends_here : siteAt 0 1 = 1 ∧ siteAt 0 7 = 79 := by decide +kernel

/-! ## The shared list -/

/-- Five rows typed from the certificate, with the raised budget of the seed. -/
def five : List (Code × Mark) := [([],⟨2891032494135920,-63343548,-5180750⟩),
  ([1],⟨4041376118524203,-28961105,-9059215⟩),([0,2],⟨4748800028323859,-21329858,-20728⟩),
  ([1,2],⟨6357414645247100,4968416,-10593632⟩),([0,0,3],⟨5577840332544457,-13642517,9071841⟩)]

def plain (p : Code × Mark) : Code × ℕ × ℤ × ℤ := (p.1,p.2.budget,p.2.x,p.2.y)

/-- The shared list starts with these rows and ends with the last row of the certificate. -/
theorem five_first : (Ticks.Real.ps.take 5).map plain = five.map plain ∧ (Ticks.Real.ps.drop 2399).map plain =
    [([1,2,3,4,5,6,7,8,9,10,11,12,13,14],1399181895949100288,270394827,21471907)] := by decide +kernel

/-- The first record differs from the seed record with budget 2891032493643304. -/
theorem old_seed : (Ticks.Real.ps.take 1).map plain ≠ [([],2891032493643304,-63343548,-5180750)] := by
  decide +kernel

/-- The record `c` without the `l` bits from bit `s` on. -/
def without (c s l : ℕ) : ℕ := Nat.sub c (Nat.shiftLeft (chunk c s l) s)

/-- A record without its key, its budget or one coordinate is refused, and so is a word with 2,399 records. -/
theorem record_missing :
    rangeCell (chunk Ticks.Real.marksWord 0 256) = true ∧
    rangeCell (without (chunk Ticks.Real.marksWord 0 256) 0 96) = false ∧
    rangeCell (without (chunk Ticks.Real.marksWord 0 256) 96 64) = false ∧
    rangeCell (without (chunk Ticks.Real.marksWord 0 256) 160 48) = false ∧
    rangeCell (without (chunk Ticks.Real.marksWord 0 256) 208 48) = false ∧
    markScan 2400 (chunk Ticks.Real.marksWord 0 (256*2399)) 37 1 (fun _ c ↦ rangeCell c) = false := by
  decide +kernel

/-! ## Rows of the block -/

noncomputable def fees : ℕ → Option ℕ := SiteWords.Real.fees.get
noncomputable def pointsAt (s : Fin 8) : ℕ := columnOf 2400 Block0.points s.val
noncomputable def exposAt (s : Fin 8) : ℕ := columnOf 2400 Block0.expos s.val

/-- The coordinate of source `i` seen from place `s`. -/
noncomputable def placed (s : Fin 8) (i : ℕ) : ℤ := shift (near (chunk Ticks.Real.marksWord (256*i+160) 48))
  (near (chunk Ticks.Real.marksWord (256*i+208) 48)) (siteAt 0 s)

/-- The discount that every reader sees. -/
noncomputable def fee (s : Fin 8) (i : ℕ) : ℤ := SiteWords.Real.fee (siteAt 0 s) i

/-- Twenty rows, the first and the last among them. -/
def twenty : List ℕ := [0,126,252,378,504,630,756,882,1008,1134,1260,1386,1512,1638,1764,1890,2016,2142,2268,2399]

/-- The rows are accepted as they are stored, at all eight sites. -/
theorem taken : ∀ s : Fin 8, ∀ i ∈ twenty,
    PayLaw 49 (placed s i) (entry (pointsAt s) i) (entry (exposAt s) i) (fee s i) := by decide +kernel

/-- One unit more in an exponent. -/
theorem expo_up : ∀ s : Fin 8, ∀ i ∈ twenty,
    ¬ ExpoLaw (placed s i) (entry (pointsAt s) i) (entry (exposAt s) i+1) ∧
    ¬ PayLaw 49 (placed s i) (entry (pointsAt s) i) (entry (exposAt s) i+1) (fee s i) := by decide +kernel

/-- One unit more in a discount. -/
theorem discount_up : ∀ s : Fin 8, ∀ i ∈ twenty,
    ¬ PayLaw 49 (placed s i) (entry (pointsAt s) i) (entry (exposAt s) i) (fee s i+1) := by decide +kernel

/-! ## The box -/

/-- The greatest exponent and discount at a given point. -/
def topExpo (Y v : ℤ) : ℤ := (4956*payoff Y v-441*10^20)/236000000
def topDiscount (k : ℕ) (e : ℤ) : ℤ := climb Bind.deep k (begin30 k e)*10^16/Bind.deep

/-- Both ends of the box pay. One step outside only the box refuses: the exponent is still allowed. -/
def edges (k : ℕ) (Y : ℤ) : Prop :=
  (∀ v ∈ [(-7500:ℤ),12500], PayLaw k Y v (topExpo Y v) (topDiscount k (topExpo Y v))) ∧
  ∀ v ∈ [(-7501:ℤ),12501], ¬ PayLaw k Y v (topExpo Y v) (topDiscount k (topExpo Y v)) ∧
    ExpoLaw Y v (topExpo Y v) ∧ 0 ≤ begin30 k (topExpo Y v) ∧
    topDiscount k (topExpo Y v)*Bind.deep ≤ climb Bind.deep k (begin30 k (topExpo Y v))*10^16

instance (k : ℕ) (Y : ℤ) : Decidable (edges k Y) := by unfold edges; infer_instance

theorem box : edges 49 (placed 1 0) ∧ edges 49 (placed 7 0) := by decide +kernel

/-! ## Damaged tables -/

def raw (V i : ℕ) : ℕ := chunk V (64*i) 64

/-- The column with the words `f 0, …, f (n-1)`. -/
def build (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  (List.range ((n+63)/64)).foldr (fun p r ↦ Nat.add ((List.range 64).foldr
    (fun j s ↦ Nat.add (bif Nat.ble n (64*p+j) then 0 else f (64*p+j)) (Nat.shiftLeft s 64)) 0)
    (Nat.shiftLeft r 4096)) 0

/-- Two rows are exchanged. -/
def trade (s t i : ℕ) : ℕ := bif Nat.beq i s then t else bif Nat.beq i t then s else i

/-- Row `d` is left out and the later ones move up. -/
def skip (d i : ℕ) : ℕ := bif Nat.blt i d then i else i+1

/-- The pages `P` to `P+q-1` at place `s`, with other columns and discounts. -/
noncomputable def tested (s : Fin 8) (W : ℕ → Option ℕ) (V E P q : ℕ) : Bool :=
  rowScan 2400 W Ticks.Real.marksWord V E P q (payCell 49 (siteAt 0 s))

/-- A rebuilt column is the stored one, so the damaged ones below differ only by the damage. -/
theorem same : ∀ s ∈ [(1 : Fin 8),7], build (raw (pointsAt s)) 2400 = pointsAt s ∧
    build (raw (exposAt s)) 2400 = exposAt s := by decide +kernel

/-- Sources 5 and 2000 exchanged in points, exponents and discounts. Every number is stored. -/
theorem exchanged :
    tested 1 (fun i ↦ fees (trade 5 2000 i)) (build (fun i ↦ raw (pointsAt 1) (trade 5 2000 i)) 2400)
      (build (fun i ↦ raw (exposAt 1) (trade 5 2000 i)) 2400) 0 1 = false ∧
    tested 7 (fun i ↦ fees (trade 5 2000 i)) (build (fun i ↦ raw (pointsAt 7) (trade 5 2000 i)) 2400)
      (build (fun i ↦ raw (exposAt 7) (trade 5 2000 i)) 2400) 31 1 = false := by decide +kernel

/-- Row 1000 dropped. It is refused at the end, where a record is missing, and by a payment on page 15. -/
theorem dropped : ∀ s ∈ [(1 : Fin 8),7], ∀ P ∈ [37,15],
    tested s (fun i ↦ fees (skip 1000 i)) (build (fun i ↦ raw (pointsAt s) (skip 1000 i)) 2399)
      (build (fun i ↦ raw (exposAt s) (skip 1000 i)) 2399) P 1 = false := by decide +kernel

/-- One of the three last numbers is missing and all others are as they were. Each is refused. -/
theorem last_missing : ∀ s ∈ [(1 : Fin 8),7],
    tested s fees (pointsAt s) (exposAt s) 37 1 = true ∧
    tested s fees (build (raw (pointsAt s)) 2399) (exposAt s) 37 1 = false ∧
    tested s fees (pointsAt s) (build (raw (exposAt s)) 2399) 37 1 = false ∧
    tested s (fun i ↦ bif Nat.beq i 2399 then none else fees i) (pointsAt s) (exposAt s) 37 1 = false ∧
    tested s (fun i ↦ bif Nat.beq i 2399 then some 0 else fees i) (pointsAt s) (exposAt s) 37 1 = false := by
  decide +kernel

/-- **Why presence is tested.** `PayLaw` accepts the pair of values -2^63 and 0 together,
while `payCell` refuses a zero exponent word, an absent discount word or a zero discount word separately. -/
theorem absent_passes : ∀ s ∈ [(1 : Fin 8),7],
    PayLaw 49 (placed s 0) (entry (pointsAt s) 0) (value 0) 0 ∧
    payCell 49 (siteAt 0 s) (chunk Ticks.Real.marksWord 0 256) (raw (pointsAt s) 0) 0 (fees 0) = false ∧
    payCell 49 (siteAt 0 s) (chunk Ticks.Real.marksWord 0 256) (raw (pointsAt s) 0) (raw (exposAt s) 0) none =
      false ∧
    payCell 49 (siteAt 0 s) (chunk Ticks.Real.marksWord 0 256) (raw (pointsAt s) 0) (raw (exposAt s) 0)
      (some 0) = false := by decide +kernel

/-! ## Wrong sources and wrong sites -/

/-- A copy of one source reads the payment of another one. -/
theorem wrong_source :
    ¬ PayLaw 49 (placed 1 5) (entry (pointsAt 1) 2000) (entry (exposAt 1) 2000) (fee 1 2000) ∧
    ¬ PayLaw 49 (placed 7 2000) (entry (pointsAt 7) 5) (entry (exposAt 7) 5) (fee 7 5) := by decide +kernel

/-- The reverse passes, because that payment is weaker. The premise cannot express it: point and coordinates are
read at the same source. -/
theorem weaker_source :
    PayLaw 49 (placed 1 2000) (entry (pointsAt 1) 5) (entry (exposAt 1) 5) (fee 1 5) ∧
    PayLaw 49 (placed 7 5) (entry (pointsAt 7) 2000) (entry (exposAt 7) 2000) (fee 7 2000) := by decide +kernel

/-- All numbers of site 1 used at site 79. The word is moved so that lane 79 holds the discount of site 1. Every one
of the 2,400 rows is refused. -/
theorem first_at_last : rowScan 2400 (fun i ↦ (fees i).map fun z ↦ Nat.shiftLeft z (192*78)) Ticks.Real.marksWord
    (pointsAt 1) (exposAt 1) 0 38 (fun c v e o ↦ !payCell 49 (siteAt 0 7) c v e o) = true := by decide +kernel

/-- All numbers of site 79 used at site 1. Every one of the 2,400 rows is refused. -/
theorem last_at_first : rowScan 2400 (fun i ↦ (fees i).map fun z ↦ Nat.shiftRight z (192*78)) Ticks.Real.marksWord
    (pointsAt 7) (exposAt 7) 0 38 (fun c v e o ↦ !payCell 49 (siteAt 0 1) c v e o) = true := by decide +kernel

/-! ## Power 48 -/

/-- Row `i` is stored and fails at power 48. -/
noncomputable def weak (s : Fin 8) (i : ℕ) : Bool :=
  (fees i).elim false fun z ↦ !payTest 48 (placed s i) (entry (pointsAt s) i) (entry (exposAt s) i)
    (Int.ofNat (PackedSite.digit z (siteAt 0 s).val))

noncomputable def failures (s : Fin 8) : ℕ := (List.range 2400).countP (weak s)

/-! At power 48 in block 0, sites 0 to 3 have 148, 121, 104 and 93 failing rows, and sites
76 to 79 have none. -/

theorem power0 : failures 0 = 148 := by decide +kernel
theorem power1 : failures 1 = 121 := by decide +kernel
theorem power2 : failures 2 = 104 := by decide +kernel
theorem power3 : failures 3 = 93 := by decide +kernel
theorem power4 : failures 4 = 0 := by decide +kernel
theorem power5 : failures 5 = 0 := by decide +kernel
theorem power6 : failures 6 = 0 := by decide +kernel
theorem power7 : failures 7 = 0 := by decide +kernel

theorem power_row :
    ¬ PayLaw 48 (placed 1 1863) (entry (pointsAt 1) 1863) (entry (exposAt 1) 1863) (fee 1 1863) ∧
    PayLaw 49 (placed 1 1863) (entry (pointsAt 1) 1863) (entry (exposAt 1) 1863) (fee 1 1863) := by decide +kernel

/-! ## The proof of one site does not fit another

The list and the tables are variables here, so this holds whatever they are. With the stored columns Lean would
open the words before it compares the sites. The second example is the same line at one site. -/

/-- error: Type mismatch
  h
has type
  Settled ps 49 (siteAt 0 1) W V E i
but is expected to have type
  Settled ps 49 (siteAt 0 7) W V E i -/
#guard_msgs in
example (ps : List (Code × Mark)) (W : ℕ → Option ℕ) (V E : ℕ) (i : Fin ps.length)
    (h : Settled ps 49 (siteAt 0 1) W V E i) : Settled ps 49 (siteAt 0 7) W V E i := h

example (ps : List (Code × Mark)) (W : ℕ → Option ℕ) (V E : ℕ) (i : Fin ps.length)
    (h : Settled ps 49 (siteAt 0 1) W V E i) : Settled ps 49 (siteAt 0 1) W V E i := h

end Domino.Motif.Bind.SourceMarks.BlockTest
