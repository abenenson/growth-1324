module

public import Growth1324.Lower.Finite.Pages.Tiers.PageCost

/-! # A cost panel read from packed literals

All three arms read the same packed words. Scores are stored once, as signed
values, and the new arms pay for the shift `seat`. The premise `Seated` is
proved here for every panel. The premise `Fits` is proved from the stored lane
widths and one evaluated comparison for each column. That comparison is part
of `paidTier`, so the tiered arm carries its cost.
-/
@[expose] public section
namespace Domino.Tier.Cost
open Domino.Tier

/-- Lane `i` of a word at stride `s`, cut to `w` bits. Core operations only. -/
def lane (s w v i : ℕ) : ℕ := Nat.mod (Nat.shiftRight v (Nat.mul s i)) (Nat.pow 2 w)

theorem lane_lt (s w v i : ℕ) : lane s w v i < 2^w := Nat.mod_lt _ (Nat.two_pow_pos w)

/-- The signed score, from a stored value offset by 32 units. -/
def signedOf (v : ℕ) : ℤ := Int.subNatNat v 320000000000000000

/-- The shift paid for by the new arms. -/
def seat (z : ℤ) : ℕ := Int.toNat (Int.add z (Int.ofNat 320000000000000000))

theorem seat_signed (v : ℕ) : seat (signedOf v) = v := by
  unfold seat signedOf
  rw [Int.subNatNat_eq_coe]
  change Int.toNat ((v:ℤ) - ((320000000000000000:ℕ):ℤ) + ((320000000000000000:ℕ):ℤ)) = v
  rw [Int.sub_add_cancel, Int.toNat_natCast]

/-- One stored column. Every field is a literal. -/
structure Cells where
  n : ℕ
  rate : ℕ
  /-- Stride 352, 343 bits used. -/
  credit : ℕ
  /-- Stride 352, 342 bits used. -/
  debit : ℕ
  /-- Stride 54. -/
  budget : ℕ
  /-- Stride 59, offset by 32 units. -/
  score : ℕ
  /-- Untrusted list of lanes that leave the bulk tier. -/
  miss : List ℕ

def Cells.signed (d : Cells) (i : ℕ) : ℤ := signedOf (lane 59 59 d.score i)

def Cells.column (d : Cells) : Column where
  k := 351
  n := d.n
  f := 8
  e := 294
  c := d.rate
  credit := lane 352 343 d.credit
  debit := lane 352 342 d.debit
  budget := lane 54 54 d.budget
  score := fun i ↦ seat (d.signed i)

def pick (a b c d : Cells) : ℕ → Cells
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- Four columns. The page words are the stored literals themselves. -/
def panel (a b c d : Cells) : Panel where
  cols := 4
  col := fun j ↦ (pick a b c d j).column
  signed := fun j ↦ (pick a b c d j).signed
  page := fun j ↦ ⟨(pick a b c d j).credit,(pick a b c d j).debit⟩
  miss := fun j ↦ (pick a b c d j).miss

theorem seated (a b c d : Cells) : (panel a b c d).Seated := by
  constructor
  intro j _ i _
  change ((seat (signedOf (lane 59 59 (pick a b c d j).score i)):ℕ):ℝ)/tick - 32 =
    ((signedOf (lane 59 59 (pick a b c d j).score i):ℤ):ℝ)/tick
  rw [seat_signed]
  unfold signedOf
  rw [Int.subNatNat_eq_coe]
  push_cast
  rw [sub_div]
  congr 1
  norm_num [tick]

/-- A short bank stored in two packed words. -/
def shortBank (C F : ℕ) : Short := ⟨88,54,lane 135 135 C,lane 49 49 F⟩
def wideBank (n s C F : ℕ) : Wide := ⟨n,lane s s C,lane s s F⟩
def ladder (m s U V : ℕ) : Ladder := ⟨m,lane s s U,lane s s V⟩

theorem quart_lt {m : ℕ} (hm : m < 2^32) : quart m < 2^167 := by
  have le : m ≤ 2^32 := hm.le
  calc
    quart m ≤ quart (2^32) := by
      unfold quart
      gcongr
    _ < 2^167 := by norm_num [quart]

set_option exponentiation.threshold 512 in
/-- A lane word is bounded by the stored widths. No score is read. -/
theorem word_le (C F b s : ℕ) (hb : b < 2^54) :
    word (shortBank C F) 294 b s ≤ 2^111 := by
  have hm : Nat.land (phase s) 4294967295 < 2^32 := by
    change Nat.land (phase s) (2^32-1) < 2^32
    rw [land_mask]
    exact Nat.mod_lt _ (Nat.two_pow_pos 32)
  have h : raw (shortBank C F) b s < 2^405 := by
    rw [raw, once_eq, once_eq]
    calc
      _ < 2^54 * (2^135 * 2^49) * 2^167 :=
        Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hb
          (Nat.mul_lt_mul'' (lane_lt _ _ _ _) (lane_lt _ _ _ _))) (quart_lt hm)
      _ = 2^405 := by norm_num
  rw [word]
  change raw (shortBank C F) b s >>> 294 + 1 ≤ _
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (h.trans_eq (by rw [← pow_add]))

set_option exponentiation.threshold 512 in
/-- The guard premises follow from the stored widths and one bound on the rate. -/
theorem column_fits (d : Cells) (C F : ℕ) (hr : d.rate < 2^239) :
    d.column.Fits (shortBank C F) where
  bits := rfl
  range i _ := by
    change seat (signedOf (lane 59 59 d.score i)) ≤ _
    rw [seat_signed]
    exact (lane_lt _ _ _ _).le.trans (by norm_num [tick])
  supply i _ := by
    change 2^8 * lane 352 343 d.credit i < 2^351
    calc
      _ < 2^8 * 2^343 :=
        Nat.mul_lt_mul_of_pos_left (lane_lt 352 343 d.credit i) (Nat.two_pow_pos 8)
      _ = 2^351 := by rw [← pow_add]
  cost i _ := by
    have p : d.rate * word (shortBank C F) 294 (lane 54 54 d.budget i) (seat (d.signed i)) ≤
        2^239 * 2^111 := Nat.mul_le_mul hr.le (word_le _ _ _ _ (lane_lt _ _ _ _))
    have q : 2^8 * lane 352 342 d.debit i ≤ 2^8 * 2^342 :=
      Nat.mul_le_mul_left _ (lane_lt _ _ _ _).le
    calc
      _ ≤ 2^8 * 2^342 + 2^239 * 2^111 := Nat.add_le_add q p
      _ = 2^351 := by norm_num

/-! ## What the tiered arm must evaluate -/

/-- The fitting check of one column. -/
def fitsOk (d : Cells) : Bool := Nat.blt d.rate (Nat.pow 2 239)

theorem fits_of_ok {d : Cells} (h : fitsOk d = true) (C F : ℕ) :
    d.column.Fits (shortBank C F) := column_fits d C F (Nat.le_of_ble_eq_true h)

/-- The tiered arm with the fitting check of every column inside it. -/
def paidTier (a b c d : Cells) (C F : ℕ) (w : Wide) : Bool :=
  (fitsOk a && fitsOk b && fitsOk c && fitsOk d) && (panel a b c d).armTier (shortBank C F) w

/-- The page part of `Panel.bill`, for one page. -/
def pagesOk (P : Panel) : Bool :=
  upto P.cols fun j ↦
    Nat.beq (P.page j).credit (pack ((P.col j).k+1) (P.col j).credit (P.col j).n) &&
    Nat.beq (P.page j).debit (pack ((P.col j).k+1) (P.col j).debit (P.col j).n)

/-- The bill splits into two bank parts and one page part. -/
theorem bill_of {P : Panel} {t : Short} {w : Wide} {l : Ladder} (hw : w.check l = true)
    (ht : t.check w = true) (hp : pagesOk P = true) : P.bill t w l = true := by
  unfold Panel.bill
  rw [hw, ht]
  exact hp

/-! ## Typed clients

Each arm gives the same proposition about the same stored literals. -/

theorem client_old {a b c d : Cells} (ok : (panel a b c d).armOld = true) :
    (panel a b c d).Meaning := Panel.armOld_sound (seated a b c d) ok

theorem client_precise {a b c d : Cells} {w : Wide} {l : Ladder} (bank : w.check l = true)
    (ok : (panel a b c d).armPrecise w = true) : (panel a b c d).Meaning :=
  Panel.armPrecise_sound (seated a b c d) (Wide.above bank) ok

theorem client_tier {a b c d : Cells} {C F : ℕ} {w : Wide} {l : Ladder}
    (bank : w.check l = true) (short : (shortBank C F).check w = true)
    (pages : pagesOk (panel a b c d) = true) (ok : paidTier a b c d C F w = true) :
    (panel a b c d).Meaning := by
  simp only [paidTier, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,run⟩ := ok
  refine Panel.armTier_sound (seated a b c d) (bill_of bank short pages) ?_ run
  intro j _
  change (pick a b c d j).column.Fits (shortBank C F)
  match j with
  | 0 => exact fits_of_ok ha C F
  | 1 => exact fits_of_ok hb C F
  | 2 => exact fits_of_ok hc C F
  | _+3 => exact fits_of_ok hd C F

end Domino.Tier.Cost
