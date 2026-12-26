module

public import Growth1324.Lower.Finite.Sites.Replay.LinearWords
public import Growth1324.Lower.FiniteHalf

/-! # Ordered row book and its common law

The source fixes the meanings of indices independently of the proposed replay.
The tape contains no proof fields. All site words have 80 wide lanes. Scalar
columns have 64-bit fields. All renewal data are in trillionths.
-/
@[expose] public section
namespace Domino.Motif.Bind.PackedSite
open Forest Checker Checker.Direct Checker.Direct.Cuts Finset

def every (n : ℕ) (p : ℕ → Bool) : Bool := (List.range n).all p

theorem atRow {p : ℕ → Bool} {n : ℕ} (h : every n p = true) {i : ℕ} (hi : i < n) :
    p i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

def both (p : Bool → Bool) : Bool := p false && p true

theorem atMode {p : Bool → Bool} (h : both p = true) (b : Bool) : p b = true := by
  cases b
  · exact (Bool.and_eq_true_iff.mp h).1
  · exact (Bool.and_eq_true_iff.mp h).2

structure Source where
  count : ℕ
  marks : ℕ
  label : ℕ → Forest
  index : Forest → ℕ
  cap7 : ℕ → ℕ → ℕ
  code : Fin marks → Code
  budget : Fin marks → ℤ
  x : Fin marks → ℤ
  y : Fin marks → ℤ
  seed : Fin marks
  picks : List (Code × Fin marks)

/-- The independent menu and the source have precisely the same labels. -/
structure Covers (W : Source) (m : Menu) : Prop where
  card : m.labels.card = W.count
  inside : ∀ i < W.count, W.label i ∈ m.labels
  back : ∀ f ∈ m.labels, W.index f < W.count ∧ W.label (W.index f) = f

structure Trace where
  H : ℕ → ℕ
  anchor : ℕ → ℕ
  V : ℕ → ℕ → ℕ

structure Row where
  size : ℕ
  key : ℕ
  parent : ℕ
  gaps : ℕ
  keep : ℕ
  inc : ℕ
  rates : ℕ
  high : ℕ
  caps : ℕ
  lower : ℕ → ℕ
  slack : Bool → ℕ → ℕ
  exactH : ℕ
  trace : Bool → Trace

structure Tape where
  count : ℕ
  marks : ℕ
  sites : ℕ
  base : ℕ
  a : ℕ
  b : ℕ
  z : ℕ → ℕ
  row : ℕ → Row

structure Book where
  src : Source
  tape : Tape

def base : ℕ := 1396242865811
def wide (n : ℕ) : ℕ := n*10000
def up (n : ℕ) : ℤ := (wide n : ℤ)
def value (a : Fin 80) (w : ℕ) : ℤ := up (lane w a)
def field (w : ℕ) : Form := .times (.word w) 10000
def fixed (n : ℕ) : Form := .scalar (wide n)
def one : ℕ := 10^16

theorem up_nn (n : ℕ) : 0 ≤ up n := Int.natCast_nonneg _
theorem value_nn (a : Fin 80) (w : ℕ) : 0 ≤ value a w := up_nn _
theorem up_base : up base = baseN := by decide
theorem cast_wide (n : ℕ) : (wide n : ℤ) = up n := rfl
theorem cast_one : (one : ℤ) = unit16 := by decide
theorem value_zero (a : Fin 80) : value a 0 = 0 := by
  simp [value,up,wide,lane,digit]

theorem read_plus (a : Fin 80) (x y : Form) :
    Form.read a (.plus x y) = Form.read a x + Form.read a y := by
  simp only [Form.read,Form.val,Nat.cast_add]
theorem read_times (a : Fin 80) (x : Form) (c : ℕ) :
    Form.read a (.times x c) = Form.read a x * (c : ℤ) := by
  simp only [Form.read,Form.val,Nat.cast_mul]
theorem read_field (a : Fin 80) (w : ℕ) : Form.read a (field w) = value a w := rfl
theorem read_fixed (a : Fin 80) (n : ℕ) : Form.read a (fixed n) = up n := rfl
theorem read_scalar (a : Fin 80) (n : ℕ) : Form.read a (.scalar n) = (n : ℤ) := rfl

/-- Big-endian order of the five-bit profile digits at a fixed length.
The end gap records the whole forest. -/
def profileDigit (p : Forest) (j : ℕ) : ℕ :=
  if j = nodes p then nodes p else nodes (kid p j)

def keyOf (p : Forest) : ℕ :=
  (List.range (nodes p)).foldl (fun k j ↦ 32*k + profileDigit p (j+1)) 0

theorem digit_code (p : Forest) {j : ℕ} (hj : j < nodes p) :
    profileDigit p (j+1) = width (Context.code p) (j+1) := by
  unfold profileDigit
  split
  · rename_i e
    have h := (Context.code_whole p).2
    rw [Context.code_length] at h
    rw [e]
    exact h.symm
  · rename_i ne
    have lt : j+1 < (Context.trace p).length := by rw [Context.trace, Context.scan_length]; omega
    have h := List.getElem?_eq_getElem lt
    rw [Context.trace_width h,kid,h]
    rfl

/-- More than 65536 rows automatically selects a wider field. -/
def pointerBits (n : ℕ) : ℕ := max 16 (Nat.log2 (n-1) + 1)

def ptr (n w j : ℕ) : ℕ := D4Replay.get w (pointerBits n) j

def priorPtr (W : Source) (i k : ℕ) (f : Forest) : Bool :=
  decide (k < i) && decide (k < W.count) && (k == W.index f) && decide (W.label k = f)

def route (B : Book) (i : ℕ) : Bool :=
  let W := B.src
  let r := B.tape.row i
  let p := W.label i
  let n := r.size
  (W.index p == i) && (n == nodes p) && decide (n ≤ 30) &&
  decide (r.key < 2^(5*n)) && (r.key == keyOf p) &&
  decide (r.gaps < 2^(pointerBits W.count*n)) &&
  (if i = 0 then decide (p = .nil) && (r.parent == 0) else
    let s := B.tape.row (i-1)
    decide (0 < n) && (decide (s.size < n) || ((s.size == n) && decide (s.key < r.key))) &&
    priorPtr W i r.parent (promote p)) &&
  every n fun j ↦ priorPtr W i (ptr W.count r.gaps j) (kid p j)

def header (B : Book) : Bool :=
  (B.tape.count == B.src.count) && (B.tape.marks == B.src.marks) &&
  (B.tape.sites == 80) && (B.tape.base == base) &&
  decide (0 < B.src.count) && decide (B.src.count ≤ 2^pointerBits B.src.count) &&
  (B.src.index .nil == 0)

def rowOf (B : Book) (p : Forest) := B.tape.row (B.src.index p)

def rateAt (r : Row) (b : Bool) (d : ℕ) : ℕ :=
  D4Replay.word r.rates (2*d + if b then 1 else 0)

def upperAt (r : Row) (d : ℕ) : ℕ := D4Replay.word r.high d
def capAt (r : Row) (d : ℕ) : ℕ := D4Replay.word r.caps d

/-- Source caps use seven decimal places. Only positive depths clamp up to
the empty rate. This conversion is independent of the proposed tape. -/
def sourceCap (W : Source) (i d : ℕ) : ℕ :=
  let c := W.cap7 i d * 100000
  if d = 0 then c else max c base

def ratesOf (B : Book) : RateTable where
  rate b p d := up (rateAt (rowOf B p) b d)
  upper p d := up (upperAt (rowOf B p) d)
  cap p d := up (capAt (rowOf B p) d)

def floorsOf (B : Book) (a : Fin 80) : FloorTable where
  slack b p d := value a ((rowOf B p).slack b d)
  lower p d := value a ((rowOf B p).lower d)

def chainAt (B : Book) (a : Fin 80) : ChainTable where
  a := value a B.tape.a
  b := up B.tape.b
  z d := value a (B.tape.z d)

/-- All scalar comparisons refer to the same row indices as the frozen rate table. -/
def ratesOK (B : Book) (p : Forest) : Bool :=
  let r := rowOf B p
  let t := rowOf B (promote p)
  (narrow r.inc && decide (r.keep < 2^47 ∧ r.rates < 2^640 ∧
    r.high < 2^320 ∧ r.caps < 2^320)) &&
  every 5 fun d ↦
    decide (capAt r d = sourceCap B.src (B.src.index p) d ∧
      upperAt r d < 2^44 ∧ capAt r d < 2^44) &&
    both (fun b ↦ decide (baseN ≤ up (rateAt r b d) ∧
      up (rateAt r b d) ≤ up (upperAt r d) ∧ up (rateAt r b d) ≤ up (capAt r d))) &&
    decide (up (upperAt r d) ≤ up (upperAt t d) ∧ up (capAt r d) ≤ up (capAt t d))

def nilOK (B : Book) : Bool :=
  let r := rowOf B .nil
  every 5 fun j ↦
    both (fun b ↦ decide (up (rateAt r b j) = baseN)) &&
    every 5 fun i ↦ decide (0 < i → i ≤ j → up (capAt r j) ≤ up (capAt r i))

def floorsOK (B : Book) (p : Forest) : Bool :=
  let r := rowOf B p
  let t := rowOf B (promote p)
  (r.exactH == r.slack false 0) &&
  every 5 fun d ↦
    both (fun b ↦ Form.le (field (r.lower d)) (field (r.slack b d))) &&
    Form.le (field (t.lower d)) (field (r.lower d))

variable {B : Book} {m : Menu}

theorem rates_sound (cov : Covers B.src m) (hn : nilOK B = true)
    (ok : ∀ i < B.src.count, ratesOK B (B.src.label i) = true) :
    RateLaw m (ratesOf B) := by
  refine ⟨?_,?_,?_⟩
  · intro f hf d hd
    obtain ⟨hi,e⟩ := cov.back f hf
    have h := ok _ hi
    rw [e] at h
    have k := atRow (Bool.and_eq_true_iff.mp h).2 (mem_range.mp hd)
    obtain ⟨q,r⟩ := Bool.and_eq_true_iff.mp k
    exact ⟨fun b ↦ of_decide_eq_true (atMode (Bool.and_eq_true_iff.mp q).2 b),
      of_decide_eq_true r⟩
  · intro d hd b
    exact of_decide_eq_true (atMode (Bool.and_eq_true_iff.mp (atRow hn (mem_range.mp hd))).1 b)
  · intro j hj i hi
    exact of_decide_eq_true (atRow (Bool.and_eq_true_iff.mp (atRow hn (mem_range.mp hj))).2
      (mem_range.mp hi))

theorem floors_sound (cov : Covers B.src m)
    (ok : ∀ i < B.src.count, floorsOK B (B.src.label i) = true) (a : Fin 80) :
    FloorLaw m (floorsOf B a) := by
  intro f hf d hd
  obtain ⟨hi,e⟩ := cov.back f hf
  have h := ok _ hi
  rw [e] at h
  obtain ⟨q,r⟩ := Bool.and_eq_true_iff.mp (atRow (Bool.and_eq_true_iff.mp h).2 (mem_range.mp hd))
  exact ⟨fun b ↦ Form.le_sound (atMode q b) a,Form.le_sound r a⟩

/-- The fixed point test is written with all subtractions moved across the comparison. -/
def startOK (B : Book) : Bool :=
  let t := B.tape
  decide (up t.b < baseN) &&
  Form.le (field (t.z 4)) (.scalar one) &&
  Form.le (.plus (.times (field (t.z 4)) (wide base)) (.times (fixed base) one))
    (.plus (.times (field t.a) one) (.times (field (t.z 4)) (wide t.b))) &&
  every 4 (fun d ↦ Form.le (field (t.z d)) (field (t.z (d+1)))) &&
  every 5 fun d ↦ if d = 0 then true else
    Form.le (field (t.z d)) (field ((rowOf B .nil).lower d))

def renewal (B : Book) (h : ℕ) : Form :=
  .plus (.times (field B.tape.a) one) (.times (field h) (wide B.tape.b))

def payment (s r : ℕ) : Form :=
  .times (.plus (.scalar one) (field s)) (wide r)

def chainOK (B : Book) (p : Forest) (b : Bool) : Bool :=
  let r := rowOf B p
  every 4 fun d ↦
    Form.le (payment (r.slack b (d+1)) (rateAt r b (d+1))) (renewal B (r.slack b d))

theorem read_renewal (B : Book) (h : ℕ) (a : Fin 80) :
    Form.read a (renewal B h) = (chainAt B a).a*unit16+(chainAt B a).b*value a h := by
  rw [renewal,read_plus,read_times,read_times,read_field,read_field,cast_one,mul_comm (value a h)]
  rfl

theorem read_payment (s r : ℕ) (a : Fin 80) :
    Form.read a (payment s r) = (unit16+value a s)*up r := by
  rw [payment,read_times,read_plus,read_scalar,read_field,cast_one]
  rfl

theorem chain_sound (hs : startOK B = true)
    (ok : ∀ p ∈ m.labels, p ≠ .nil → ∀ b, chainOK B p b = true) (a : Fin 80) :
    ChainLaw m (ratesOf B) (floorsOf B a) (chainAt B a) := by
  simp only [startOK,Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨small,top⟩,fixedPt⟩,mono⟩,lower⟩ := hs
  refine ⟨⟨up_nn _,of_decide_eq_true small,Form.le_sound top a,?_⟩,fun _ _ ↦ value_nn _ _,
    fun d hd ↦ Form.le_sound (atRow mono (mem_range.mp hd)) a,?_,?_⟩
  · have u := Form.le_sound fixedPt a
    simp only [read_plus,read_times,read_field,read_fixed,cast_one,cast_wide,up_base] at u
    change value a (B.tape.z 4)*(baseN-up B.tape.b) ≤ (value a B.tape.a-baseN)*unit16
    linarith only [u]
  · intro d hd pos
    have e := atRow lower (mem_range.mp hd)
    rw [ite_eq_right (show d ≠ 0 by omega)] at e
    exact Form.le_sound e a
  · intro p hp ne b
    refine ⟨fun _ _ ↦ value_nn _ _,?_⟩
    intro d hd
    have t := Form.le_sound (atRow (ok p hp ne b) (mem_range.mp hd)) a
    rw [read_payment,read_renewal] at t
    exact t

end Domino.Motif.Bind.PackedSite
