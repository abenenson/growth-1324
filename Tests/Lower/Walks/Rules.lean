module

public import Growth1324.Lower.Finite.Walks.TreeWalk

/-! # Controls for the slack rule, the selector and the plan rule

All numbers here are synthetic. The slacks, floor rows, heights and pass values are written out as
numerals, and the tests compare selected values. One rate is raised so
that the smaller slack does not fall under promotion, and the stored rows are needed. Every law is then
proved for a menu of nine labels, and damaged tables are refused. -/
@[expose] public section
namespace Domino.Motif.Bind.Rule.Test
open Finset Forest Checker Checker.Direct Checker.Direct.Cuts

/-! ## Labels and tables -/

def leaves : ℕ → Forest
  | 0 => .nil
  | n+1 => .node .nil (leaves n)

def tower : ℕ → Forest
  | 0 => .nil
  | n+1 => .node (tower n) .nil

/-- A root over `k` leaves. -/
def stem (k : ℕ) : Forest := .node (leaves k) .nil

/-- One leaf and then a tower. -/
def side (k : ℕ) : Forest := .node .nil (tower k)

/-- Thirteen vertices, with a pass at every position from the third on. -/
def deep : Forest := stem 12

/-- One leaf and then empty gaps down to depth five, past the last stored column. -/
def late : Forest := side 6

/-- Widths of the gaps after the first, with the end gap. -/
def wide (f : Forest) : Code := ((Context.gaps f++[f]).drop 1).map nodes

def demo : Menu where
  labels := {.nil,leaves 1,tower 2,leaves 2,tower 3,stem 2,.node (leaves 1) (leaves 1),side 2,leaves 3}
  empty := by decide +kernel
  singleton := by decide +kernel
  closed := by decide +kernel
  internal := by decide +kernel

def listed : List Forest := [leaves 1,tower 2,leaves 2,tower 3,stem 2,.node (leaves 1) (leaves 1),side 2,
  leaves 3,leaves 4,leaves 5,leaves 6,leaves 7,leaves 8,leaves 9,leaves 10,leaves 11,leaves 12,deep,
  tower 4,tower 5,tower 6,tower 7,late]

/-- The last term puts the smaller slack of `123` below that of `12`. -/
def rates : RateTable where
  rate b f d := if f = .nil then baseN else
    baseN+100000000000*((rawKey (wide f)%97 : ℕ) : ℤ)+1000000000*d+(if b then 700000000001 else 0)+
      (if f = leaves 3 then 1600000000000000 else 0)
  upper f d := baseN+100000000000000*(20-(nodes f : ℤ))+d
  cap f d := baseN+5000000000000000-1000000000000*d+3*(20-(nodes f : ℤ))

def runs : RunTable where
  left _ _ := 0
  right _ _ := 0
  keep p := 100000000000*((rawKey p%1009 : ℕ) : ℤ)+100000000000000*p.length+123456789

/-- The labels `003` and `013` are not picked. Their entries here are traps of both signs. -/
def bills : BillTable where
  lo p := if p = [0,0,3] then -9000000000000000 else if p = [0,1,3] then 9000000000000000 else
    if rawKey p%2 = 1 then -(runs.keep p/3) else 100000000000*((rawKey p%31 : ℕ) : ℤ)+7
  hi _ := 0

def chain : ChainTable := ⟨16962428658110000,11000000000000007,
  fun d ↦ [100000000000001,200000000000003,300000000000005,400000000000007,500000000000009].getD d 0⟩

/-- Depth zero in both modes: a code, the slack for mode `false` and the slack for mode `true`. -/
def columns : List (Code × ℤ × ℤ) := [
  ([1],2354071765192988,2313702614982128),
  ([0,2],2509324092637705,2428825532556459),
  ([1,2],4168423946515674,4122339403039365),
  ([0,0,3],2657977567690204,2576751601552780),
  ([0,1,3],4336856106908430,4271393690153065),
  ([0,2,3],4362673364838813,4276773339189918),
  ([1,0,3],5590578732429501,5261347823921961),
  ([1,2,3],4114505971516589,3867345446594496),
  ([1,2,3,4],5825886204495114,5585227543165873),
  ([1,2,3,4,5],7302917883643568,7026583921077148),
  ([1,2,3,4,5,6],8629220360774369,8272093311961566),
  ([1,2,3,4,5,6,7],9822307982767789,9354095584430251),
  ([1,2,3,4,5,6,7,8],10914702763751877,10307960238306876),
  ([1,2,3,4,5,6,7,8,9],11916718790274442,11158667987350453),
  ([1,2,3,4,5,6,7,8,9,10],12858773359827772,11939049326166591),
  ([1,2,3,4,5,6,7,8,9,10,11],13720874683101976,12640000970433499),
  ([1,2,3,4,5,6,7,8,9,10,11,12],14534800330627863,13296135342014981),
  ([0,1,2,3,4,5,6,7,8,9,10,11,13],14561170010281146,14540672487810675),
  ([0,0,0,4],2790869852909827,2709018895753350),
  ([0,0,0,0,5],4515135853614788,2810295047201918),
  ([0,0,0,0,0,6],5916243972979299,4536286728500543),
  ([0,0,0,0,0,0,7],7037395593999192,5922936499512479),
  ([1,0,0,0,0,0,7],9178797981423265,6509083921409972)]

/-- Floor rows at the labels that others promote to, and at no other label. -/
def rows : List (Code × List ℤ) := [
  ([1],[2313702614982128,3632020804414562,3465699197284256,3348146981381123,3265063587989138]),
  ([0,2],[2428825532556459,4055778316622277,5336958905393620,6345853018650048,7140328736067726]),
  ([1,2],[3867345446594496,3632020804414562,3465699197284256,3348146981381123,3265063587989138]),
  ([0,0,3],[2576751601552780,4169628735606055,5423742229426090,6411137944155286,7188539550477965]),
  ([1,2,3],[3867345446594496,3632020804414562,3465699197284256,3348146981381123,3265063587989138]),
  ([1,2,3,4],[5585227543165873,6547757247980055,7306015464765123,7903353068916055,8373920941442596]),
  ([1,2,3,4,5],[7026583921077148,7674744847059539,8185105395690292,8586961883007114,8903382243768189]),
  ([1,2,3,4,5,6],[8272093311961566,8653990005839893,8954670393238108,9191406069892479,9377795628671766]),
  ([1,2,3,4,5,6,7],[9354095584430251,9510779185901480,9634171631448687,9731346105981710,9807872996019623]),
  ([1,2,3,4,5,6,7,8],
    [10307960238306876,10255455404982156,10214117871275936,10181572151266038,10155948067209462]),
  ([1,2,3,4,5,6,7,8,9],
    [11158667987350453,10927298830969408,10745126422827468,10601689609085183,10488751684391676]),
  ([1,2,3,4,5,6,7,8,9,10],
    [11939049326166591,11550841402075766,11245051176588104,11004180838315032,10814447470930504]),
  ([1,2,3,4,5,6,7,8,9,10,11],
    [12640000970433499,12094590731066080,11665136284686262,11326984813324010,11060724814009671]),
  ([1,2,3,4,5,6,7,8,9,10,11,12],
    [13296135342014981,12619160806984901,12085926327240224,11665911714757125,11335077097365861]),
  ([0,0,0,4],[2709018895753350,4281125950342843,5519524798273635,6495050677092058,7263502856305626]),
  ([0,0,0,0,5],[2810295047201918,4361624401054530,5583717234010532,6546446590800921,7304856548978146]),
  ([0,0,0,0,0,6],[4536286728500543,5717260288563861,6647357297829974,7379871600439810,7956775810952836])]

def zero (b : Bool) (f : Forest) : ℤ :=
  let x := (pickOf columns (wide f)).getD (0,0)
  if b then x.2 else x.1

def low (f : Forest) : Option (ℕ → ℤ) := (pickOf rows (wide f)).map fun r d ↦ r.getD d 0

def empty (d : ℕ) : ℤ :=
  [150000000000001,200000000000003,300000000000005,400000000000007,600000000000009].getD d 0

def floors : FloorTable := floorsBy chain rates zero empty low

def picks : List (Code × ℕ) := [([1],0),([0,2],1),([1,2],2),([0,2,3],3),([1,0,3],4),([1,2,3],5),([0,0,0,4],6),
  ([1,2,3,4],7),([0,0,0,0,5],8),([1,2,3,4,5],9),([0,0,0,0,0,6],10),([1,2,3,4,5,6],11),([0,0,0,0,0,0,7],12),
  ([1,0,0,0,0,0,7],13),([1,2,3,4,5,6,7],14),([1,2,3,4,5,6,7,8],15),([1,2,3,4,5,6,7,8,9],16),
  ([1,2,3,4,5,6,7,8,9,10],17),([1,2,3,4,5,6,7,8,9,10,11],18),([1,2,3,4,5,6,7,8,9,10,11,12],19),
  ([0,1,2,3,4,5,6,7,8,9,10,11,13],20)]

def keys : List ℕ := [33,1026,1058,32835,33795,33859,1048580,1083492,33554437,34671749,1073741830,1109495974,
  34359738375,35433480199,35503871175,1136123877608,36355964083465,1163390850670890,37228507221468491,
  1191312231086991724,36931878873899247981]

def index : PickTable ℕ := ⟨21,5,fun i ↦ keys.getD i 0,id⟩

theorem index_ok : index.pickOk picks = true := by decide +kernel

theorem index_find (p : Code) : index.find p = pickOf picks p := PickTable.pickOk_sound index_ok p

theorem paid_ok (c : Code) : index.paid c = (pickOf picks c).isSome :=
  (PickTable.pickOk_law index_ok).paid_eq c

abbrev due : Forest → List (ℤ × ℤ) := chargesOf wide index.paid runs chain bills
abbrev plan : Bool → Forest → PlanTable := planRule rates floors chain due
abbrev top (mode : Bool) (p : Forest) : ℤ := topValue due p (state rates floors chain due mode p)

/-! ## The rules against written numbers -/

/-- The value of each plan gives back the two stored columns, for 23 labels in both modes. -/
theorem same_zero : ∀ mode : Bool, ∀ p ∈ listed,
    floors.slack mode p 0 = top mode p*unit16/rates.rate mode p 0-unit16 := by decide +kernel

theorem same_slacks :
    (List.range 5).map (floors.slack false deep) = [14561170010281146,13616098667755633,
      12871676182718656,12285302370976624,11823421574815471] ∧
    (List.range 5).map (floors.slack true deep) = [14540672487810675,13598770124598820,
      12856880993506568,12272531964498869,11812269135812484] ∧
    (List.range 5).map (floors.slack false late) = [9178797981423265,9375916716696858,
      9531178827217216,9653471926039062,9749796479596130] ∧
    (List.range 5).map (floors.slack true late) = [6509083921409972,7272210901867309,
      7873267831951108,8346674202458269,8719539700941879] := by decide +kernel

theorem same_heights :
    (List.range 13).map (plan false deep).H = [200000000000003,300000000000005,2433575673619630,
      4232657910241801,4162255321436237,5866536058864297,7338316594948640,8660669952645109,
      9850696015557364,10940643364842629,11940623167964683,12880932660386015,13741484633007025] ∧
    (List.range 13).map (plan true deep).H = [150000000000001,200000000000003,2354071765192988,
      4168423946515674,4114505971516589,5825886204495114,7302917883643568,8629220360774369,
      9822307982767789,10914702763751877,11916718790274442,12858773359827772,13720874683101976] ∧
    (List.range 7).map (plan false late).H = [200000000000003,2354071765192988,3999918427798260,
      5296255850590119,6317304851354350,7121524935331074,7759164035242181] ∧
    (List.range 7).map (plan true late).H = [150000000000001,2313702614982128,3632020804414562,
      3465699197284256,3348146981381123,3265063587989138,4720933662897806] := by decide +kernel

theorem same_passes :
    (List.range 14).map ((plan false deep).pass 13).V = [0,916082084773662,1783169860258699,
      2368483532113994,3228622729457320,3126793025842634,3652916638641151,3665469007817971,
      3854366234526538,3666606250647039,3637940651033678,3266895822164623,2808721943817045,
      34299498695328706] ∧
    (List.range 14).map ((plan true deep).pass 13).V = [0,909411584156377,1767021446651709,
      2347383355727025,3206611131690010,3108009702811401,3635844199259100,3650592375776736,
      3841647249253551,3655940962205750,3629052780664404,3259682249055221,2803102111271548,
      34272591898506043] ∧
    (List.range 3).map ((plan false (leaves 3)).pass 2).V = [0,209398125925931,19795029068181178] ∧
    (List.range 3).map ((plan true (leaves 3)).pass 2).V = [0,208373625308647,19731631862488180] := by
  decide +kernel

/-! ## All laws on the nine labels -/

theorem rates_ok : RateLaw demo rates := by decide +kernel
theorem start_ok : StartLaw chain empty := by decide +kernel

theorem safe_ok : ∀ f ∈ demo.labels, f ≠ .nil → ∀ mode : Bool, ∀ d ∈ range 5,
    0 ≤ floors.slack mode f d := by decide +kernel

theorem rows_ok : ∀ f ∈ demo.labels, rowOk floors low f = true := by decide +kernel

theorem floors_ok : FloorLaw demo floors := floorsBy_floor rows_ok (by decide +kernel)
theorem chain_ok : ChainLaw demo rates floors chain := floorsBy_chain rates_ok start_ok safe_ok
theorem low_ok : ∀ f ∈ demo.labels, 0 ≤ floors.lower f 0 := floorsBy_low (by decide) rows_ok safe_ok

theorem keep_ok : ∀ g ∈ demo.labels, 0 ≤ runs.keep (wide g) := by decide +kernel
theorem bill_ok : ∀ x ∈ picks, 0 ≤ runs.keep x.1+bills.lo x.1 := by decide +kernel

/-! ## One walk for all labels -/

def twig (own : Bool) (p : Forest) (kids next : Grove) : Grove :=
  .node own p ((Context.trace p).getLastD (false,.nil)) kids next

def line (f : ℕ → Forest) (own : ℕ → Bool) : ℕ → ℕ → Grove
  | 0, _ => .nil
  | n+1, k => twig (own k) (f k) (line f own n (k+1)) .nil

/-- Thirty-five nodes. Twelve of them are prefixes that are no labels here. -/
def tree : Grove := twig true (leaves 1)
  (twig true (tower 2)
    (twig true (tower 3) (line tower (fun _ ↦ true) 4 4)
      (twig true (stem 2) (line stem (Nat.beq 12) 10 3) (twig true (.node (leaves 1) (leaves 1)) .nil .nil)))
    (twig true (leaves 2)
      (twig true (side 2) (line side (Nat.beq 6) 4 3)
        (twig true (leaves 3) (line leaves (fun _ ↦ true) 9 4) .nil)) .nil)) .nil

theorem tree_grows : tree.grows .nil = true := by decide +kernel
theorem tree_labels : tree.labels.length = 23 ∧ ∀ p ∈ listed, p ∈ tree.labels := by decide +kernel
theorem tree_cover : ∀ p ∈ demo.labels, p ≠ .nil → p ∈ tree.labels := by decide +kernel

theorem walks_ok : ∀ mode : Bool, tree.walk rates floors chain due mode (none,[]) = true := by decide +kernel

/-- `PlanLaw` as `Growth1324.Lower.Check.SiteTables` states it, for every nonempty label and both modes. -/
theorem plans_ok (mode : Bool) {p : Forest} (mem : p ∈ demo.labels) (ne : p ≠ .nil) :
    PlanLaw rates floors chain wide picks runs bills mode p (plan mode p) :=
  plan_of_laws rates_ok chain_ok low_ok keep_ok bill_ok (fun q _ ↦ charges_law paid_ok q) mem ne
    (Grove.walk_sound tree_grows (walks_ok mode) p (tree_cover p mem ne))

/-- The same law for one label by extending its prefix state and checking the final payment. -/
theorem grown (mode : Bool) : PlanLaw rates floors chain wide picks runs bills mode (leaves 3)
    (plan mode (leaves 3)) :=
  (plan_extends (q := leaves 2) (e := (true,leaves 2)) rates_ok chain_ok low_ok keep_ok bill_ok
    (fun q _ ↦ charges_law paid_ok q) (by decide +kernel) (by decide +kernel) rfl
    (by revert mode; decide +kernel)).2

/-- The test with explicit signs accepts all 23 labels, thirteen vertices and depth five included. -/
theorem tests_ok : ∀ mode : Bool, ∀ p ∈ listed, planOk rates floors chain due mode p = true := by
  decide +kernel

theorem deep_ok (mode : Bool) : PlanLaw rates floors chain wide picks runs bills mode deep (plan mode deep) :=
  planOk_sound (charges_law paid_ok) (by decide) (tests_ok mode deep (by decide +kernel))

theorem late_ok (mode : Bool) : PlanLaw rates floors chain wide picks runs bills mode late (plan mode late) :=
  planOk_sound (charges_law paid_ok) (by decide) (tests_ok mode late (by decide +kernel))

/-- The hints of `late` run past the last stored depth. -/
theorem late_reads : (List.range 7).map (fun k ↦ capN rates (Hint.read false late k)) =
      [rates.cap .nil 1,rates.rate false (leaves 1) 0,rates.rate false (leaves 1) 1,
        rates.rate false (leaves 1) 2,rates.rate false (leaves 1) 3,rates.rate false (leaves 1) 4,baseN] ∧
    storedN floors chain (Hint.read false late 6) = chain.z 4 := by decide +kernel

theorem cuts : cut deep = stem 11 ∧ cut late = side 5 ∧ cut (.node (leaves 1) (leaves 1)) = tower 2 ∧
    cut (leaves 1) = .nil ∧ cut .nil = .nil := by decide +kernel

/-- One unit more at one label stops the walk. -/
theorem walk_refused : ∀ mode : Bool, ∀ p ∈ [leaves 1,stem 2,deep,late],
    tree.walk rates (floorsBy chain rates (fun b f ↦ zero b f+if f = p then 1 else 0) empty low) chain due
      mode (none,[]) = false := by decide +kernel

/-- A missing vertex, a wrong flag and a wrong gap are no steps. -/
theorem trees_refused : Grove.grows .nil (.node true (leaves 2) (true,leaves 1) .nil .nil) = false ∧
    Grove.grows (leaves 1) (.node true (tower 2) (true,.nil) .nil .nil) = false ∧
    Grove.grows (leaves 2) (.node true (leaves 3) (true,leaves 1) .nil .nil) = false := by decide +kernel

/-! ## Slacks: what is refused -/

/-- One unit more is never paid, at any label and in either mode. -/
theorem zero_greatest : ∀ mode : Bool, ∀ p ∈ listed,
    ¬(unit16+(floors.slack mode p 0+1))*rates.rate mode p 0 ≤ top mode p*unit16 := by decide +kernel

theorem slack_greatest : ∀ mode : Bool, ∀ p ∈ listed, ∀ d ∈ range 4,
    ¬(unit16+(floors.slack mode p (d+1)+1))*rates.rate mode p (d+1) ≤
      chain.a*unit16+chain.b*floors.slack mode p d := by decide +kernel

/-- A chain that pays too little gives a negative slack. Replacing it by zero would break the payment. -/
theorem negative_stays : nextSlack ⟨baseN,0,fun _ ↦ 0⟩ (baseN+1) 0 < 0 ∧
    ¬(unit16+max 0 (nextSlack ⟨baseN,0,fun _ ↦ 0⟩ (baseN+1) 0))*(baseN+1) ≤ baseN*unit16+0*0 := by
  decide +kernel

theorem poor_refused : StartLaw ⟨baseN,0,fun _ ↦ 0⟩ (fun _ ↦ 0) ∧ ¬ChainLaw demo rates
    (floorsBy ⟨baseN,0,fun _ ↦ 0⟩ rates (fun _ _ ↦ 0) (fun _ ↦ 0) fun _ ↦ none) ⟨baseN,0,fun _ ↦ 0⟩ := by
  decide +kernel

/-- At some listed label the false-mode slack at depth zero fails the true-mode payment. -/
theorem modes_refused : ¬∀ p ∈ listed,
    (unit16+floors.slack false p 0)*rates.rate true p 0 ≤ top true p*unit16 := by decide +kernel

def pack (l : List ℕ) : ℕ := l.foldr (fun v n ↦ n*2^64+v) 0

/-- Both columns as numbers with 64 bits for each slack. -/
theorem words_same :
    (List.range 23).map (word64 (pack (columns.map fun x ↦ x.2.1.toNat))) = columns.map (fun x ↦ x.2.1) ∧
    (List.range 23).map (word64 (pack (columns.map fun x ↦ x.2.2.toNat))) = columns.map (fun x ↦ x.2.2) := by
  decide +kernel

/-- The last value that fits, and one that does not and spoils its neighbour. -/
theorem words_edge : word64 (pack [2^64-1,5]) 0 = 2^64-1 ∧ word64 (pack [2^64-1,5]) 1 = 5 ∧
    word64 (pack [2^64-1,5]) 2 = 0 ∧ word64 (pack [2^64,5]) 0 = 0 ∧ word64 (pack [2^64,5]) 1 = 6 := by
  decide +kernel

/-! ## Floor rows: what is refused -/

/-- The smaller slack alone does not fall under promotion here. -/
theorem smaller_refused : ¬FloorLaw demo (floorsBy chain rates zero empty fun _ ↦ none) := by decide +kernel

/-- The stored row where it is really lower than the smaller slack, and elsewhere where it is equal. -/
theorem rows_needed :
    floors.lower (leaves 2) 0 < min (floors.slack false (leaves 2) 0) (floors.slack true (leaves 2) 0) ∧
    floors.lower (leaves 1) 1 < min (floors.slack false (leaves 1) 1) (floors.slack true (leaves 1) 1) ∧
    ∀ f ∈ listed, f ≠ leaves 1 → f ≠ leaves 2 → ∀ d ∈ range 5,
      floors.lower f d = min (floors.slack false f d) (floors.slack true f d) := by decide +kernel

/-- Another row at one label. -/
def other (p : Forest) (r : Option (ℕ → ℤ)) : FloorTable :=
  floorsBy chain rates zero empty fun f ↦ if f = p then r else low f

/-- One row missing, one unit too high for promotion from above, and one unit too low for it from below. -/
theorem falls_refused :
    ¬FloorLaw demo (other (leaves 1) none) ∧ ¬FloorLaw demo (other (leaves 2) none) ∧
    fallOk (other (leaves 2) (some fun d ↦ floors.lower (leaves 2) d+1)) (leaves 3) = false ∧
    fallOk (other (leaves 2) (some fun d ↦ floors.lower (leaves 1) d-1)) (leaves 2) = false ∧
    fallOk floors (leaves 2) = true ∧ fallOk floors (leaves 3) = true := by decide +kernel

/-- A row above one of the slacks, at one depth only, and a negative row. -/
theorem rows_refused :
    rowOk floors (fun _ ↦ some fun d ↦ floors.slack true (leaves 2) d+if d = 4 then 1 else 0) (leaves 2) =
      false ∧
    rowOk floors (fun _ ↦ some (floors.slack false (leaves 2))) (leaves 2) = false ∧
    rowOk floors (fun _ ↦ some fun _ ↦ -1) (leaves 2) = false ∧
    rowOk floors (fun _ ↦ some (floors.slack true (leaves 2))) (leaves 2) = true := by decide +kernel

/-! ## The selector: what is refused -/

theorem digits : rawKey [0,34] = rawKey [1,2] ∧ codeKey [0,34] = none ∧ codeKey [1,2] = some 1058 := by
  decide +kernel

/-- The search without the bound on digits. -/
def loose (p : Code) : Option ℕ :=
  bif index.hits (rawKey p) then some (index.val (index.place (rawKey p))) else none

/-- The search without the comparison of keys. -/
def blind (p : Code) : Option ℕ := (codeKey p).map fun x ↦ index.val (index.place x)

theorem digit_guard : loose [0,34] = some 2 ∧ index.find [0,34] = none ∧ pickOf picks [0,34] = none ∧
    index.find [1,2] = some 2 := by decide +kernel

theorem key_guard : blind [1,1] = some 1 ∧ index.find [1,1] = none ∧ pickOf picks [1,1] = none := by
  decide +kernel

theorem edges : index.find [] = none ∧ index.find [1] = some 0 ∧
    index.find [0,1,2,3,4,5,6,7,8,9,10,11,13] = some 20 ∧ index.find [0,1,2,3,4,5,6,7,8,9,10,11,14] = none ∧
    index.find [0,0,3] = none ∧ index.find [0,1,3] = none := by decide +kernel

theorem radix_edges : codeKey [31] = some 63 ∧ codeKey [32] = none ∧ codeKey [] = some 1 ∧
    codeKey [0] = some 32 ∧ codeKey [0,0] = some 1024 := by decide +kernel

def twice : List (Code × ℕ) := [([1],5),([1,2],6),([1],7),([1,2],6)]
def small (keys vals : List ℕ) (depth : ℕ) : PickTable ℕ :=
  ⟨keys.length,depth,fun i ↦ keys.getD i 0,fun i ↦ vals.getD i 0⟩

/-- With repeated codes the first entry wins, as in the list search. -/
theorem first_wins (p : Code) : (small [33,1058] [5,6] 1).find p = pickOf twice p :=
  PickTable.firstOk_sound (row := id) (by decide +kernel) p

theorem first_value : pickOf twice [1] = some 5 := by decide +kernel

theorem later_refused : (small [33,1058] [7,6] 1).firstOk twice (fun i ↦ [2,1].getD i 0) = false ∧
    (small [33,1058] [7,6] 1).find [1] ≠ pickOf twice [1] := by decide +kernel

/-- Repeated keys, keys out of order, a short search, a missing row, a wrong value and a large digit. -/
theorem lists_refused :
    (small [33,33] [5,7] 1).pickOk [([1],5),([1],7)] = false ∧
    (small [1058,33] [6,5] 1).pickOk [([1,2],6),([1],5)] = false ∧
    (small [33,1026,1058] [0,1,2] 1).pickOk [([1],0),([0,2],1),([1,2],2)] = false ∧
    (small [33,1026,1058] [0,1,2] 2).pickOk [([1],0),([0,2],1),([1,2],2)] = true ∧
    (small [33,1026] [0,1] 1).pickOk [([1],0),([0,2],1),([1,2],2)] = false ∧
    (small [33,1026] [0,2] 1).pickOk [([1],0),([0,2],1)] = false ∧
    (small [1058] [1] 0).pickOk [([0,34],1)] = false ∧
    (small [1058] [1] 0).firstOk [([0,34],1)] id = false ∧
    (small [] [] 0).pickOk [] = true := by decide +kernel

/-- A search of too small a depth really misses an entry. -/
theorem short_misses : (small [33,1026,1058] [0,1,2] 1).find [1,2] = none := by decide +kernel

/-- The same guards for a column of integers, such as the retained sums. -/
def sums : PickTable ℤ := ⟨2,1,fun i ↦ [33,1058].getD i 0,fun i ↦ [70,110].getD i 0⟩

theorem sums_eq (p : Code) : readCode sums p = (pickOf [([1],70),([1,2],110)] p).getD 0 :=
  readCode_eq (PickTable.pickOk_law (by decide +kernel)) p

theorem sums_guard : readCode sums [1,2] = 110 ∧ readCode sums [0,34] = 0 ∧ readCode sums [1,1] = 0 := by
  decide +kernel

/-! ## Plans: what is refused -/

/-- The law can be tested as it stands. Lean finds the two instances only one at a time. -/
instance decPass (U H s i : ℕ → ℤ) (size u : ℕ) (P : PassTable) : Decidable (PassLaw U H s i size u P) :=
  inferInstance

instance decPlan (S : FloorTable) (mode : Bool) (p : Forest) (P : PlanTable) :
    Decidable (PlanLaw rates S chain wide picks runs bills mode p P) := by
  unfold PlanLaw
  infer_instance

/-- The bills with both traps removed. -/
def clean : BillTable := {bills with lo := fun p ↦ if p = [0,0,3] ∨ p = [0,1,3] then 0 else bills.lo p}

/-- For the listed forests, zeroing the two skipped entries leaves the charges unchanged. -/
theorem skipped_free : ∀ q ∈ listed, due q = chargesOf wide index.paid runs chain clean q := by
  decide +kernel

/-- The charges if every label were paid. -/
def greedy : Forest → List (ℤ × ℤ) := chargesOf wide (fun _ ↦ true) runs chain bills

/-- If they were paid, the negative entry would fail its sign and the positive one its bound. -/
theorem skipped_refused :
    planOk rates floors chain greedy false (tower 3) = false ∧
    top false (stem 2) < topValue greedy (stem 2) (state rates floors chain greedy false (stem 2)) ∧
    ¬PlanLaw rates floors chain wide picks runs bills false (stem 2)
      (planRule rates floors chain greedy false (stem 2)) := by
  decide +kernel

/-- A list that does pick the negative label fails the sign that `BillLaw` asks for. -/
theorem listed_refused : ¬∀ x ∈ ([0,0,3],21)::picks, 0 ≤ runs.keep x.1+bills.lo x.1 := by decide +kernel

def raise (P : PlanTable) (k : ℕ) (x : ℤ) : PlanTable :=
  {P with H := fun i ↦ if i = k then P.H i+x else P.H i}

def lift (P : PlanTable) (u k : ℕ) (x : ℤ) : PlanTable := {P with pass := fun j ↦
  {P.pass j with V := fun i ↦ if j = u ∧ i = k then (P.pass j).V i+x else (P.pass j).V i}}

/-- Heights one unit higher and pass values two units higher are refused, inside and at the end. -/
theorem plans_refused : ∀ mode : Bool,
    (∀ k ∈ range 3, ¬PlanLaw rates floors chain wide picks runs bills mode (leaves 3)
      (raise (plan mode (leaves 3)) k 1)) ∧
    ¬PlanLaw rates floors chain wide picks runs bills mode (leaves 3) (lift (plan mode (leaves 3)) 2 2 2) ∧
    ¬PlanLaw rates floors chain wide picks runs bills mode (leaves 3) (lift (plan mode (leaves 3)) 3 3 2) ∧
    ¬PlanLaw rates floors chain wide picks runs bills mode (leaves 3) (lift (plan mode (leaves 3)) 3 0 1) := by
  decide +kernel

/-- Each sign is tested: a retained sum, a ceiling, a stored height and a paid increment. -/
theorem signs_refused :
    planOk rates floors chain (chargesOf wide index.paid {runs with keep := fun _ ↦ -1} chain bills) false
      (leaves 2) = false ∧
    planOk {rates with cap := fun _ _ ↦ 0} floors chain due false (leaves 1) = false ∧
    planOk rates {floors with lower := fun _ _ ↦ -1} chain due true (leaves 1) = false ∧
    planOk rates floors chain (chargesOf wide index.paid runs chain {bills with lo := fun p ↦ -runs.keep p-1})
      false (leaves 2) = false := by decide +kernel

/-- An increment of exactly zero passes the test of the signs. -/
theorem zero_increment :
    (chargesOf wide index.paid runs chain {bills with lo := fun p ↦ -runs.keep p} (leaves 2)).map Prod.snd = [chain.a,0] ∧
    (chargesOf wide index.paid runs chain {bills with lo := fun p ↦ -runs.keep p} (leaves 2)).all pairOk = true := by
  decide +kernel

end Domino.Motif.Bind.Rule.Test
