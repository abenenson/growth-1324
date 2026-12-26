import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Check.Payments.Labels.LexicographicDigit

/-! The key scan with a cheaper label number, equal to `joinScan` for every store and plan.

At a key that ends its word, `bareTest` takes the label number from `unrank`, and `tag` finds it by walking the list of all 6917
letters. `PayShard.fastTag` counts the position instead. Here that count reads its ten counts a row from one numeral, and the
label's forest comes from the memo tables that the scan already uses. -/
namespace PriceKey
open Graph Forest Graph.Binding.KeyPack Word22
open Tile (Run depth)

/-! ### The position of a letter -/

/-- The counts of `PayShard.counts` for fuel 0 to 18, ten cells of 16 bits a row. -/
def countWord : Nat := 0x1b05419a476434411bc00ad4030c00960011000079fa1b04269520ce1372084d028600850010000071f2080712fc13980d35063c02100075000f000050c8212908060af508a2049201a90066000e000032101eb7027105940560034101500058000d00001c7d1592092402700323023c0104004b000c00000f4a0d32085f00c401ab017700c4003f000b000007e5076405cd029100c300e7008f0034000a000003fd03e7037c0250004000820064002a0009000001ff01fd01e9019200bd003f004200210008000000ff00ff00fd00eb00a600160028001900070000007f007f007f007d006d00380015001200060000003f003f003f003f003d002f0008000c00050000001f001f001f001f001f001d0011000700040000000f000f000f000f000f000f000d0003000300000007000700070007000700070007000500020000000300030003000300030003000300030001000000010001000100010001000100010001000100000000000000000000000000000000000000000000

def cellQ (f a : Nat) : Nat := (countWord >>> (16*(10*f+a))) % 65536

/-- The numeral satisfies the recurrence of the counts. -/
def countsOK : Bool := (List.range 18).all fun f => (List.range 10).all fun a =>
  Nat.beq (cellQ (f+1) a)
    ((if a = 0 then 0 else cellQ f (a-1) + 1) + (if f+1 = 2*a then 0 else cellQ f a))

theorem counts_ok : countsOK = true := by decide +kernel

theorem cell_zero : ∀ a, a < 10 → cellQ 0 a = 0 := by decide +kernel

theorem cell_eq {f a : Nat} (hf : f ≤ 18) (ha : a < 10) :
    cellQ f a = PayShard.cell (PayShard.counts f) a := by
  induction f generalizing a with
  | zero => rw [cell_zero a ha]; rfl
  | succ f ih =>
    have t := List.all_eq_true.mp (List.all_eq_true.mp counts_ok f (List.mem_range.mpr hf)) a
      (List.mem_range.mpr ha)
    rw [Nat.eq_of_beq_eq_true t,PayShard.counts,PayShard.cell,Array.getElem?_ofFn,dite_eq_left ha]
    simp only [Option.getD_some]
    rw [ih (by omega) ha]
    by_cases e : a = 0
    · rw [ite_eq_left e,ite_eq_left e]
    · rw [ite_eq_right e,ite_eq_right e,ih (by omega) (by omega)]

/-- `PayShard.digit` over the numeral. The depth argument, which it never reads, is gone. -/
def digitQ : Nat → Nat → Bool → Word → Nat
  | 0, _, _, _ => 0
  | _+1, _, _, [] => 0
  | f+1, a, b, false :: w => strict (a-1) (fun c => digitQ f c true w) + b.toNat
  | f+1, a, b, true :: w => digitQ f a false w +
      (if a = 0 then 0 else cellQ f (a-1) + 1) + b.toNat

theorem digit_eq {f a : Nat} (d : Nat) (b : Bool) (w : Word) (hf : f ≤ 18) (ha : a < 10) :
    digitQ f a b w = PayShard.digit f d a b w := by
  induction f generalizing d a b w with
  | zero => rfl
  | succ f ih =>
    match w with
    | [] => rfl
    | false :: w =>
      rw [digitQ,PayShard.digit,strict_eq,ih (d+1) true w (by omega) (by omega)]
    | true :: w =>
      rw [digitQ,PayShard.digit,ih (d-1) false w (by omega) ha]
      by_cases e : a = 0
      · rw [ite_eq_left e,ite_eq_left e]
      · rw [ite_eq_right e,ite_eq_right e,cell_eq (by omega) (by omega)]

def tagQ : Word → Nat
  | [] => 1
  | b :: w => 2 + digitQ 18 9 false (b :: w)

theorem tag_eq {w : Word} (h : Legal w) : tagQ w = tag w := by
  rw [← PayShard.tagEq h]
  cases w with
  | nil => rfl
  | cons b w =>
    rw [tagQ,PayShard.fastTag,ite_eq_right (List.cons_ne_nil b w),
      digit_eq 0 false (b :: w) (Nat.le_refl 18) (by omega)]

/-! ### The label of a rank -/

def labelM (M : Memo) (i : Nat) : Nat :=
  if i < M.lay 0 10 then 0 else
    let p := splitBy M.grp 10 (i - M.lay 0 10)
    tagQ (cutLabel (growM M p.1 p.1 (p.2 / M.lay 1 (10-p.1+1))))

theorem label_eq {M : Memo} (h : M.OK) {i : Nat} (hi : i < 520198) :
    labelM M i = (unrank i).label := by
  have u : total (layer 0) 10 = units := rfl
  have w (d : Nat) : total (layer 1) (d+1) = span 1 d := rfl
  simp only [labelM,h.lay,splitBy_eq h.grp,growM_eq h,u,w]
  by_cases c : i < units
  · rw [ite_eq_left c,unrank,ite_eq_left c]
    rfl
  have lt : i - units < total groupWidth 10 := by
    have a := unit_count
    have b : total groupWidth 10 = 422929 := marked_count
    omega
  obtain ⟨d,j,e,hd,hj,_⟩ := block_decode lt
  have legal := (label_decode hd (pair_decode hj).1).1
  have shown : (unrank i).label = tag (cutLabel (unrankF d (j / span 1 (10-d)))) := by
    rw [unrank,ite_eq_right c,decodeGroup,e]
    rfl
  rw [ite_eq_right c,shown,e]
  exact tag_eq legal

/-- The label number of any rank. Past the last key it is the old one. -/
def labelAt (i : Nat) : Nat :=
  if i < 520198 then labelM grid.memo i else (unrank i).label

theorem label_at (i : Nat) : labelAt i = (unrank i).label := by
  unfold labelAt
  split
  next h => exact label_eq grid_ok.memo_ok h
  next => rfl

/-! ### The scan -/

section
variable (D : Nat → Key) (R : Key → Nat) (J : Joint) (lab : Nat → Bool)

/-- `bareTest` with that label at the end of a word. The other windows are unchanged. -/
def bareQ (i start : Nat) : Window → Test
  | .finish _ => fun c w => strict (labelAt i) fun l =>
      Nat.ble l 6918 && (Nat.beq w ((6918-l)*ones) && (!c || lab l))
  | t => bareTest R J lab i start t

def singleQ (i : Nat) : Option Nat :=
  let k := D i
  strict (i - R k) fun start => strict (src J k.saved i) fun h =>
    lane J i (field h (pos k.saved)) (tagBits h (pos k.saved))
      (bareQ R J lab i start (window k))

def runQ (a : Nat) (r : Run) : Option Nat :=
  plus (sumRange (fun i => strict i (singleQ D R J lab)) (depth r.ones) a r.ones)
    (sumRange (fun j => strict (a+r.ones+8*j) (octetJ D R J)) (depth r.octs) 0 r.octs)

def planQ : Nat → List Run → Option Nat
  | _, [] => some 0
  | a, r::rs => plus (runQ D R J lab a r) (planQ (a+r.len) rs)

theorem bare_eq (i start : Nat) (t : Window) :
    bareQ R J lab i start t = bareTest R J lab i start t := by
  cases t with
  | finish => simp only [bareQ,bareTest,label_at]
  | fixed => rfl
  | entry => rfl
  | digit => rfl

theorem single_eq : singleQ D R J lab = singleJ D R J lab := by
  funext i
  simp only [singleQ,singleJ,bare_eq]

theorem run_eq (a : Nat) (r : Run) : runQ D R J lab a r = runJ D R J lab a r := by
  rw [runQ,runJ,single_eq]

theorem plan_eq (a : Nat) (p : List Run) : planQ D R J lab a p = planJ D R J lab a p := by
  induction p generalizing a with
  | nil => rfl
  | cons r p ih => rw [planQ,planJ,run_eq,ih]

end

/-- `joinScan` with the counted label. -/
def scanQ (J : Joint) (lab : Nat → Bool) (a : Nat) (p : List Run) : Option Nat :=
  planQ (operandsM grid.memo) (withinM grid.memo) J lab a p

/-- **The same scan,** for every store, label set, start and plan. -/
theorem scan_quick (J : Joint) (lab : Nat → Bool) (a : Nat) (p : List Run) :
    joinScan J lab a p = scanQ J lab a p :=
  (plan_eq _ _ J lab a p).symm

/-! ### Samples at both ends of the list -/

/-- Labels at ranks 97269 and 436691, and a lower bound of 2 at each of the last 16 ranks. -/
theorem label_samples : labelAt 97269 = 1 ∧ labelAt 436691 = 4864 ∧
    (List.range 16).all (fun j => Nat.ble 2 (labelAt (520182+j))) = true := by
  decide +kernel

end PriceKey
