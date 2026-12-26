module

public import Growth1324.Lower.Finite.Pages.Shards.CheckedPrices
public import Tests.Lower.Pages.StoredRows
public import Tests.Lower.Samples.TableFormat

/-! # The stored price table from end to end, and its refusals

Three synthetic rows are read against the 13 by 9 grid at `1100001/100000`. The quotes are
computed from that grid, so no price is written down here. The rows lie in two shards, with one
debit, one single sum and partners stored in order 1, 0, 2. No production row is used.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut.CheckedHand
open Domino.Matched Domino.Tier Rows Cover
open Axes (S)
open Domino.Checker (Mark dot)
open Domino.Checker.Direct (Code Params Cache)
noncomputable section

/-! ## Rows, quotes and shards -/

def cfg : Params := ShortEleven.config
def grid : Checker.Direct.Chart.Grid := Checker.Direct.Chart.smallGrid
def db : Cache := grid.cache Checker.Direct.Chart.rowHint Checker.Direct.Chart.colHint

def code : ℕ → Code
  | 1 => [1]
  | 2 => [0,2]
  | _ => []
/-- Rows 0, 1 and 2, then five fillers. Every budget is different. -/
def marks : List Mark := [⟨30*10^14,2*10^7,0⟩,⟨25*10^14,0,10^7⟩,⟨20*10^14,-10^7,10^7⟩,
  ⟨10*10^14,0,0⟩,⟨11*10^14,0,0⟩,⟨12*10^14,0,0⟩,⟨13*10^14,0,0⟩,⟨14*10^14,0,0⟩]
def mk (i : ℕ) : Mark := marks.getD i ⟨0,0,0⟩
def rows : List (Code × Mark) := [(code 0,mk 0),(code 1,mk 1),(code 2,mk 2)]

/-- The price of the pair on the grid. Fillers get a fixed one, which no row reads. -/
def quote (i j : ℕ) : ℕ :=
  bif Nat.ble 3 i || Nat.ble 3 j then (1000+10*i+j)*10^12 else
    bif Nat.ble j i then (Checker.Direct.lhs cfg db (code i) (code j)).getD 0
    else (Checker.Direct.lhs cfg db (code j) (code i)).getD 0

/-- A debit in the lane of the pair `(2,0)` and a single sum in the lane of `(1,1)`, in ticks. -/
def owed (i j : ℕ) : ℕ := bif Nat.beq i 2 && Nat.beq j 0 then 17*10^12 else 0
def solo (i j : ℕ) : ℕ := bif Nat.beq i 1 && Nat.beq j 1 then 3*10^14 else 0
def lift (z : ℤ) : ℕ := (z+9223372036854775808).toNat

/-- Row `i` against the partners `js`, with the budgets of `m` and the prices of `q`. -/
def pageOf (m : ℕ → Mark) (q : ℕ → ℕ → ℕ) (i : ℕ) (js : List ℕ) : Page :=
  ⟨js.length,put 192 (js.map fun j ↦ (q i j+owed i j-solo i j)*S*den),
    put 192 (js.map fun j ↦ owed i j*S*den),put 64 (js.map fun j ↦ (m j).budget),
    put 64 (js.map fun j ↦ lift (m j).x),put 64 (js.map fun j ↦ lift (m j).y),
    put 128 (js.map fun j ↦ solo i j*10^16)⟩
/-- Partners 1 and 0 on the first page, in that order, and partner 2 alone on the second. -/
def colOf (m : ℕ → Mark) (q : ℕ → ℕ → ℕ) (i : ℕ) : Column :=
  ⟨(m i).budget,(m i).x,(m i).y,10^32,[pageOf m q i [1,0],pageOf m q i [2]]⟩
def shardA : Shard := ⟨den,[2,3,0,4].map (colOf mk quote)⟩
def shardB : Shard := ⟨den,[5,6,7,1].map (colOf mk quote)⟩

def packWith (lens : List ℕ) (g : Cost.Cells → Cost.Cells) (s : Shard) : Pack :=
  ⟨lens,s,s.cols.map fun c ↦ c.pages.map fun p ↦ g (honest s.den c p [])⟩
def packs : List Pack := [packWith [2,1] id shardA,packWith [2,1] id shardB]
def lines : List Line :=
  [⟨0,2,[⟨0,1⟩]⟩,⟨1,3,[⟨0,1⟩,⟨0,0⟩]⟩,⟨0,0,[⟨0,1⟩,⟨0,0⟩,⟨1,0⟩]⟩]
def reads (ls : List Line) : Bool := coverOk rows quote (packs.map Pack.shard) ls

/-! ## The positive control -/

theorem target_ok : Checker.Direct.Chart.rationalTarget 1100001 100000 cfg = true := by
  decide +kernel
theorem whole_ok : Checker.Direct.Chart.wholeOk rows = true := by decide +kernel
theorem payment : Checker.Direct.Chart.authenticate rows quote cfg db = true := by decide +kernel
theorem packs_ok : packsOk Bank.shortC Bank.shortF packs = true := by decide +kernel
theorem lines_ok : reads lines = true := by decide +kernel

/-- No premise is open. The nine ordered comparisons hold at `1100001/100000`. -/
theorem table_checked :
    (Checker.Direct.Chart.menu rows (Checker.Direct.Chart.legal_of whole_ok)).Checked
      (100000/1100001)
      (1100001/100000 - Checker.Direct.Cuts.joint (100000/1100001) [] []) := by
  have result := Checker.Direct.Chart.stored_checked target_ok whole_ok
    Checker.Direct.Chart.accepted payment Bank.bank_ok Bank.short_ok packs_ok lines_ok
  simpa only [Nat.cast_ofNat] using result

theorem table_tie : Checker.Direct.Chart.QuoteTie rows quote (packs.map Pack.shard) :=
  Checker.Direct.Chart.tie_of_lines Bank.bank_ok Bank.short_ok packs_ok lines_ok

theorem lines_exact : lines.length = 3 ∧ ∀ k l, lines[k]? = some l → l.spots.length = k+1 :=
  cover_exact lines_ok

/-! ## The raw cap -/

def pairs : List (ℕ × ℕ) := [(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)]
def home (i j : ℕ) : Page := pageOf mk quote i (bif Nat.beq j 2 then [2] else [1,0])
def lane (j : ℕ) : ℕ := bif Nat.beq j 0 then 1 else 0
/-- The smallest price that the raw cap accepts. The penalty on a debit lowers it. -/
def least (i j : ℕ) : ℕ := quote i j - penalty*owed i j/B
def rawCap (v i j : ℕ) : Bool := laneOk (mk i) (mk j) v den (colOf mk quote i) (home i j) (lane j)
/-- A cap on the credit after division by `cut`, against the undivided price. -/
def dividedCap (v i j : ℕ) : Bool :=
  Nat.ble ((home i j).credit den (colOf mk quote i) (lane j)/cut)
    (v*(D^3*S*B*den) + (home i j).debit (lane j))

/-- The least price is accepted and one tick less is refused, for each of the six pairs. -/
theorem raw_edges : (pairs.map fun t ↦ [rawCap (least t.1 t.2) t.1 t.2,
    rawCap (least t.1 t.2-1) t.1 t.2]) = List.replicate 6 [true,false] := by decide +kernel
/-- At a price of one tick the divided cap accepts all six lanes and the raw cap refuses them. -/
theorem divided_open : (pairs.map fun t ↦ [dividedCap 1 t.1 t.2,rawCap 1 t.1 t.2]) =
    List.replicate 6 [true,false] := by decide +kernel

/-- One pair of the table at its least price less `u` ticks. -/
def lowered (t : ℕ × ℕ) (u i j : ℕ) : ℕ :=
  bif Nat.beq i t.1 && Nat.beq j t.2 then least i j-u else quote i j
theorem cover_edges : (pairs.map fun t ↦
    [coverOk rows (lowered t 0) (packs.map Pack.shard) lines,
      coverOk rows (lowered t 1) (packs.map Pack.shard) lines]) =
    List.replicate 6 [true,false] := by decide +kernel

/-! ## Paid shards for a table that the grid does not support -/

/-- Row 0 with budget one. Its shards carry the price 1.01 for every pair of rows. -/
def rich (i : ℕ) : Mark := bif Nat.beq i 0 then ⟨D,0,0⟩ else mk i
def full (_ _ : ℕ) : ℕ := 101*10^14
def richRows : List (Code × Mark) := [(code 0,rich 0),(code 1,rich 1),(code 2,rich 2)]
def richA : Shard := ⟨den,[2,3,0,4].map (colOf rich full)⟩
def richB : Shard := ⟨den,[5,6,7,1].map (colOf rich full)⟩
def richPacks : List Pack := [packWith [2,1] id richA,packWith [2,1] id richB]

/-- The guard accepts the shards and the positions are right at the price 1.01. -/
theorem rich_paid : packsOk Bank.shortC Bank.shortF richPacks = true ∧
    coverOk richRows full (richPacks.map Pack.shard) lines = true := by decide +kernel
/-- At the price one the pair `(0,0)` is an exact equality, `1*1*exp 0 = 1`. The positions are still
right, but with no lane listed the test of the two packs fails. -/
theorem even_refused : packsOk Bank.shortC Bank.shortF
      [packWith [2,1] id ⟨den,[2,3,0,4].map (colOf rich fun _ _ ↦ D)⟩,
        packWith [2,1] id ⟨den,[5,6,7,1].map (colOf rich fun _ _ ↦ D)⟩] = false ∧
    coverOk richRows (fun _ _ ↦ D) [⟨den,[2,3,0,4].map (colOf rich fun _ _ ↦ D)⟩,
      ⟨den,[5,6,7,1].map (colOf rich fun _ _ ↦ D)⟩] lines = true := by decide +kernel
/-- The price 1.01 is not the price of the grid, so the table is not authenticated. -/
theorem rich_unfunded : Checker.Direct.Chart.authenticate richRows full cfg db = false := by
  decide +kernel
/-- At the prices of the grid no list of positions is accepted. -/
theorem rich_refused (ls : List Line) :
    coverOk richRows quote (richPacks.map Pack.shard) ls = false :=
  uncovered (i := ⟨0,by decide⟩) (j := ⟨0,by decide⟩) le_rfl (by decide +kernel) ls
/-- The divided cap would let the same lane through at the price of the grid. -/
theorem rich_divided : Nat.ble ((pageOf rich full 0 [1,0]).credit den (colOf rich full 0) 1/cut)
    (quote 0 0*(D^3*S*B*den) + (pageOf rich full 0 [1,0]).debit 1) = true := by decide +kernel

/-! ## Positions -/

def edit (r : ℕ) (g : List Spot → List Spot) : List Line :=
  match lines[r]? with
  | none => []
  | some l => lines.set r {l with spots := g l.spots}
def moved (r : ℕ) (x : ℕ × ℕ) : Bool :=
  match lines[r]? with
  | none => false
  | some l => reads (lines.set r ⟨x.1,x.2,l.spots⟩)
def spread (m : ℕ) : List (ℕ × ℕ) := (List.range (3*m)).map fun n ↦ (n/m,n%m)

/-- Pages 0 to 2 and lanes 0 to 2 for each pair. Only the right spot of nine is accepted. -/
theorem spots_only : (pairs.map fun t ↦ (spread 3).filter fun x ↦
    reads (edit t.1 fun s ↦ s.set t.2 ⟨x.1,x.2⟩)) =
    [[(0,1)],[(0,1)],[(0,0)],[(0,1)],[(0,0)],[(1,0)]] := by decide +kernel
/-- Shards 0 to 2 and columns 0 to 4 for each row. Only the right column of fifteen is accepted. -/
theorem homes_only : ((List.range 3).map fun r ↦ (spread 5).filter (moved r)) =
    [[(0,2)],[(1,3)],[(0,0)]] := by decide +kernel
/-- One spot dropped, then one repeated, for each pair. -/
theorem spots_exact : (pairs.map fun t ↦ [reads (edit t.1 fun s ↦ s.eraseIdx t.2),
    reads (edit t.1 fun s ↦ s.take (t.2+1) ++ s.drop t.2)]) =
    List.replicate 6 [false,false] := by decide +kernel
/-- One line dropped, then one repeated, for each row. Then the lines in reverse and none. -/
theorem lines_only : ((List.range 3).map fun r ↦ [reads (lines.eraseIdx r),
    reads (lines.take (r+1) ++ lines.drop r)]) = List.replicate 3 [false,false] ∧
    reads lines.reverse = false ∧ reads [] = false := by decide +kernel
/-- The two shards exchanged under the same positions. -/
theorem shards_only : coverOk rows quote [shardB,shardA] lines = false := by decide +kernel

/-- Without the second shard no lane holds the pair `(1,0)`, whatever positions are sent. -/
theorem missing_refused (ls : List Line) : coverOk rows quote [shardA] ls = false :=
  uncovered (i := ⟨1,by decide⟩) (j := ⟨0,by decide⟩) (Nat.zero_le 1) (by decide +kernel) ls
theorem missing_untied : ¬ Checker.Direct.Chart.QuoteTie rows quote [shardA] := fun t ↦
  Bool.eq_false_iff.mp (by decide +kernel : anyLane (rows.get ⟨1,by decide⟩).2
    (rows.get ⟨0,by decide⟩).2 (quote 1 0) [shardA] = false)
    (covers_need (Checker.Direct.Chart.tie_iff.mp t).2 (i := ⟨1,by decide⟩) (j := ⟨0,by decide⟩)
      (Nat.zero_le 1))

/-! ## The other premises -/

/-- One price raised by a tick, for each pair. The grid does not support it. -/
def raised (t : ℕ × ℕ) (i j : ℕ) : ℕ :=
  bif Nat.beq i t.1 && Nat.beq j t.2 then quote i j+1 else quote i j
theorem raised_refused : (pairs.map fun t ↦
    Checker.Direct.Chart.authenticate rows (raised t) cfg db) = List.replicate 6 false := by
  decide +kernel
/-- A nearby target and the target 11.000001, with the parameters of 11.00001. -/
theorem target_refused : [Checker.Direct.Chart.rationalTarget 1100002 100000 cfg,
    Checker.Direct.Chart.rationalTarget 11000001 1000000 cfg,
    Checker.Direct.Chart.rationalTarget 1100001 0 cfg] = List.replicate 3 false := by
  decide +kernel
/-- The code `[0]` ends in a gap that is not whole, and `[2]` is not clipped. -/
theorem code_refused : [Checker.Direct.Chart.wholeOk [([0],mk 0)],
    Checker.Direct.Chart.wholeOk [([2],mk 0)]] = List.replicate 2 false := by decide +kernel

/-- One fault in the first pack, beside the good second one. -/
def beside (k : Pack) : Bool := packsOk Bank.shortC Bank.shortF [k,packWith [2,1] id shardB]
theorem pack_faults : [beside (packWith [2,1] id shardA),
      beside (packWith [2,1] (fun d ↦ {d with rate := d.rate-1}) shardA),
      beside (packWith [2,1] (fun d ↦ {d with credit := d.credit+1}) shardA),
      beside (packWith [2,1] (fun d ↦ {d with budget := d.budget-1}) shardA),
      beside (packWith [2,1] (fun d ↦ {d with score := d.score-1}) shardA),
      beside (packWith [2,1] (fun d ↦ {d with miss := [2]}) shardA),
      beside (packWith [3] id shardA),beside (packWith [2,1] id {shardA with den := 0})] =
    [true,false,false,false,false,false,false,false] := by decide +kernel

end
end Domino.Shard.Cut.CheckedHand
