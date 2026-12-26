import Growth1324.Upper.Check.Payments.Columns.Features.StrideMove
import Growth1324.Upper.Check.Payments.Columns.Gap.GapBlocks
import Growth1324.Upper.Check.Production.TableReaders

/-! One block of a feature column on whole words, equal to `PayBlocks.part`.

`PayBlocks.part` builds a block state by state. `quick` cuts the rows of the block out of the
feature bank, selects the column with one mask and moves its fields to the stride of the stored
word. The largest entry comes from comparisons of all fields at once. `quick_eq` proves that both
give the same Boolean, so a refusal carries over as well as an acceptance. -/
namespace FeatureColumns
open Packed Word22 PayPack PayBlocks
open TableCodec (Bank)

-- The elaborator may evaluate powers up to 2^1144, the bits of a row of the bank. The kernel does
-- not read this option.
set_option exponentiation.threshold 1200

variable {φ : Bank}

/-! ### Rows of the feature bank -/

theorem nat_lt (h : φ.stride = 44) (i : ℕ) : φ.nat i < 2^44 := by
  unfold Bank.nat
  split
  · rw [h]
    exact Nat.mod_lt _ (Nat.two_pow_pos 44)
  · exact Nat.two_pow_pos 44

/-- `N` fields of part `p`, from its field `o` on. -/
def seg (φ : Bank) (p o N : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (φ.parts.get 0 φ.depth p) (44*o)) (Nat.sub (Nat.pow 2 (44*N)) 1)

theorem seg_eq (h : φ.stride = 44) {p o N : ℕ} (fit : o+N ≤ φ.per)
    (here : φ.per*p+o+N ≤ φ.total) :
    seg φ p o N = digits 44 N fun k => φ.nat (φ.per*p+o+k) := by
  change (φ.parts.get 0 φ.depth p >>> (44*o)) &&& (2^(44*N)-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,← digits_fields]
  refine digits_congr fun k hk => ?_
  have pos : 0 < φ.per := by omega
  have d : (φ.per*p+o+k) / φ.per = p := by
    rw [Nat.add_assoc,Nat.mul_add_div pos,Nat.div_eq_of_lt (by omega),Nat.add_zero]
  have r : (φ.per*p+o+k) % φ.per = o+k := by
    rw [Nat.add_assoc,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  unfold Bank.nat Bank.part
  rw [ite_eq_left (by omega),d,r,h,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul,← pow_add,← Nat.mul_add]

/-- Read rows `a` to `a+m-1` from at most two adjacent parts under the bounds of `rows_eq`. -/
def rows (φ : Bank) (a m : ℕ) : ℕ :=
  let p := 26*a / φ.per
  let o := 26*a % φ.per
  cond (Nat.ble (o+26*m) φ.per) (seg φ p o (26*m))
    (Nat.add (seg φ p o (φ.per-o))
      (Nat.shiftLeft (seg φ (p+1) 0 (26*m-(φ.per-o))) (44*(φ.per-o))))

theorem rows_eq (h : φ.stride = 44) (pos : 0 < φ.per) {a m : ℕ} (size : 26*m ≤ φ.per)
    (here : 26*(a+m) ≤ φ.total) :
    rows φ a m = digits 44 (26*m) fun k => φ.nat (26*a+k) := by
  have whole := Nat.div_add_mod (26*a) φ.per
  have lt := Nat.mod_lt (26*a) pos
  unfold rows
  dsimp only
  generalize 26*a / φ.per = p at whole ⊢
  generalize 26*a % φ.per = o at whole lt ⊢
  cases e : Nat.ble (o+26*m) φ.per with
  | true =>
    have fit := Nat.le_of_ble_eq_true e
    rw [Bool.cond_true,seg_eq h fit (by omega),whole]
  | false =>
    have big : φ.per < o+26*m := by
      refine Nat.lt_of_not_le fun le => ?_
      rw [Nat.ble_eq_true_of_le le] at e
      exact Bool.false_ne_true e.symm
    have next : φ.per*(p+1) = φ.per*p+φ.per := Nat.mul_succ _ _
    rw [Bool.cond_false]
    change seg φ p o (φ.per-o) + seg φ (p+1) 0 (26*m-(φ.per-o)) <<< (44*(φ.per-o)) = _
    rw [seg_eq h (by omega) (by omega),seg_eq h (by omega) (by omega),Nat.shiftLeft_eq,
      Nat.mul_comm _ (2^(44*(φ.per-o))),whole]
    have cut : 26*m = (φ.per-o)+(26*m-(φ.per-o)) := by omega
    conv_rhs => rw [cut,digits_split]
    refine congrArg (fun z => _ + 2^(44*(φ.per-o)) * z) (digits_congr fun k _ => ?_)
    exact congrArg φ.nat (by omega)

/-! ### One column of a block -/

/-- Column `j` of the rows in `R`, still at the stride of a row. -/
def field (R j M : ℕ) : ℕ := Nat.land (Nat.shiftRight R (44*j)) M

/-- Entry `j` of row `a+i` for `i < m`, and zero after that. -/
def entry (φ : Bank) (a m j i : ℕ) : ℕ := if i < m then φ.nat (26*(a+i)+j) else 0

theorem entry_lt (h : φ.stride = 44) (a m j i : ℕ) : entry φ a m j i < 2^44 := by
  unfold entry
  split
  · exact nat_lt h _
  · exact Nat.two_pow_pos 44

theorem entry_off {a m j i : ℕ} (h : m ≤ i) : entry φ a m j i = 0 :=
  ite_eq_right (Nat.not_lt.mpr h)

theorem field_eq (h : φ.stride = 44) {a m j k : ℕ} (hj : j < 26) :
    field (digits 44 (26*m) fun q => φ.nat (26*a+q)) j (mask 1144 k 44) =
      digits 1144 (2^k) (entry φ a m j) := by
  change ((digits 44 (26*m) fun q => φ.nat (26*a+q)) >>> (44*j)) &&& mask 1144 k 44 = _
  rw [mask_eq,land_low _ _ _ _ (by norm_num)]
  refine digits_congr fun i _ => ?_
  have small : ∀ q, q < 26*m → (fun q => φ.nat (26*a+q)) q < 2^44 := fun _ _ => nat_lt h _
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_add,
    show 44*j+1144*i = 44*(26*i+j) by ring]
  by_cases lt : i < m
  · rw [digits_read small (by omega),entry,ite_eq_left lt]
    exact congrArg φ.nat (by ring)
  · rw [entry_off (Nat.not_lt.mp lt)]
    have b := Nat.lt_of_lt_of_le (digits_lt small)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 44*(26*m) ≤ 44*(26*i+j)))
    exact (congrArg (· % 2^44) (Nat.div_eq_of_lt b)).trans (Nat.zero_mod _)

/-- Keep the first `m` fields of `U` at stride 1144. For a sufficiently long unit word each is one. -/
def marks (U m : ℕ) : ℕ := Nat.land U (Nat.sub (Nat.pow 2 (1144*m)) 1)

theorem marks_eq {k m : ℕ} (size : m ≤ 2^k) :
    marks (units 1144 k) m = digits 1144 m fun _ => 1 := by
  change units 1144 k &&& (2^(1144*m)-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,units_eq]
  exact digits_first size fun _ => Nat.one_lt_two_pow (by norm_num)

/-! ### The largest entry -/

/-- Bit 44 of `v + c` in each marked field `v`. -/
def over (W O c : ℕ) : ℕ := Nat.land (Nat.shiftRight (Nat.add W (Nat.mul c O)) 44) O

theorem over_eq {m c : ℕ} {v : ℕ → ℕ} (small : ∀ i, v i < 2^44) (hc : c ≤ 2^44) :
    over (digits 1144 m v) (digits 1144 m fun _ => 1) c =
      digits 1144 m fun i => (v i + c) / 2^44 % 2 := by
  change ((digits 1144 m v + c * digits 1144 m fun _ => 1) >>> 44) &&& _ = _
  rw [digits_join]
  simp only [Nat.mul_one]
  refine bit_fields (by norm_num) fun i _ => ?_
  have a := small i
  refine Nat.lt_of_lt_of_le (by omega : v i + c < 2^45) ?_
  exact Nat.pow_le_pow_right (by decide) (by norm_num)

/-- Every marked field is within `b` of the bias. -/
def within (W O b : ℕ) : Bool :=
  and (Nat.beq (over W O (2^44-1-(2^42+b))) 0) (Nat.beq (over W O (2^44-(2^42-b))) O)

theorem within_iff {m b : ℕ} {v : ℕ → ℕ} (small : ∀ i, v i < 2^44) :
    within (digits 1144 m v) (digits 1144 m fun _ => 1) b = true ↔
      ∀ i, i < m → v i ≤ 2^42+b ∧ 2^42 ≤ v i + b := by
  have bit : ∀ c i, i < m → (fun i => (v i + c) / 2^44 % 2) i < 2^1144 := fun c i _ =>
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide) : _ < 2^1)
      (Nat.pow_le_pow_right (by decide) (by norm_num))
  have one : ∀ i, i < m → (fun _ => 1 : ℕ → ℕ) i < 2^1144 := fun _ _ =>
    Nat.one_lt_two_pow (by norm_num)
  have none : ∀ i, i < m → (fun _ => 0 : ℕ → ℕ) i < 2^1144 := fun _ _ => Nat.two_pow_pos _
  have zero : ∀ c, digits 1144 m (fun i => (v i + c) / 2^44 % 2) = 0 ↔
      ∀ i, i < m → (v i + c) / 2^44 % 2 = 0 := by
    intro c
    have r := digits_inj (bit c) none
    rw [digits_zero (v := fun _ => 0) fun _ _ => rfl] at r
    exact r
  unfold within
  rw [Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq,over_eq small (by omega),over_eq small (by omega),
    zero,digits_inj (bit _) one]
  constructor
  · rintro ⟨hi,lo⟩ i h
    have a := hi i h
    have c := lo i h
    have s := small i
    omega
  · intro h
    constructor
    · intro i hi
      have a := h i hi
      have s := small i
      omega
    · intro i hi
      have a := h i hi
      have s := small i
      omega

theorem peak_le {m : ℕ} {g : Packed.Vec} {b : ℤ} (pos : 0 ≤ b) :
    peak m g ≤ b ↔ ∀ i, i < m → |g i| ≤ b := by
  induction m generalizing g with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),fun _ => pos⟩
  | succ m ih =>
    rw [peak,max_le_iff,ih]
    constructor
    · rintro ⟨z,h⟩ i hi
      cases i with
      | zero => exact z
      | succ i => exact h i (by omega)
    · exact fun h => ⟨h 0 (by omega),fun i hi => h (i+1) (by omega)⟩

/-- All distances are at most `b`. If `b > 0`, at least one exceeds `b-1`. -/
def peakOK (W O b : ℕ) : Bool :=
  and (within W O b) (or (Nat.beq b 0) (not (within W O (b-1))))

theorem peakOK_iff {m b : ℕ} {v : ℕ → ℕ} (small : ∀ i, v i < 2^44) {g : Packed.Vec}
    (hg : ∀ i, i < m → g i = (v i : ℤ) - 2^42) :
    peakOK (digits 1144 m v) (digits 1144 m fun _ => 1) b = true ↔ peak m g = (b : ℤ) := by
  have range : ∀ c : ℕ, within (digits 1144 m v) (digits 1144 m fun _ => 1) c = true ↔
      peak m g ≤ (c : ℤ) := by
    intro c
    rw [within_iff small,peak_le (Int.natCast_nonneg c)]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [hg i hi,abs_le]
    omega
  have low := peak_nonneg m g
  unfold peakOK
  rw [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Bool.not_eq_true',← Bool.not_eq_true,range,
    range]
  omega

/-! ### One block -/

/-- The stored word holds `C` in fields `a` to `a+m-1`. -/
def wordOK (s w a m C : ℕ) : Bool :=
  Nat.beq C (Nat.land (Nat.shiftRight w (s*a)) (Nat.sub (Nat.pow 2 (s*m)) 1))

/-- The packed form of `PayBlocks.part` for column `j` of a feature bank. -/
def quick (φ : Bank) (s k : ℕ) (w : ℤ) (a m j b : ℕ) : Bool :=
  strict (rows φ a m) fun R => strict (mask 1144 k 44) fun M =>
    strict (marks (units 1144 k) m) fun O => forceList (masks s 1144 k) fun l =>
      strict (field R j M) fun F => strict w.toNat fun w =>
        and (peakOK F O b) (wordOK s w a m (squeeze s 1144 l F))

/-- What the packed form assumes of a feature bank. -/
structure Shape (φ : Bank) : Prop where
  stride : φ.stride = 44
  total : φ.total = 26*16796
  per : 26*1024 ≤ φ.per

/-- For a bank of shape `Shape`, both checks agree for every word when `44 ≤ s ≤ 1144`, `m ≤ min (2^k) 1024`, `a+m ≤ 16796` and `j < 26`. -/
theorem quick_eq (h : Shape φ) {s k a m j b : ℕ} {w : ℤ} (lo : 44 ≤ s) (hi : s ≤ 1144)
    (size : m ≤ 2^k) (short : m ≤ 1024) (here : a+m ≤ 16796) (hj : j < 26) :
    quick φ s k w a m j b =
      part s offset (fun i => TableCodec.phi φ i j) w a m (b : ℤ) := by
  have per := h.per
  have total := h.total
  have small := entry_lt h.stride a m j
  have le : 2^44 ≤ 2^s := Nat.pow_le_pow_right (by decide) lo
  have off : ∀ i, m ≤ i → entry φ a m j i = 0 := fun _ hi => entry_off hi
  have value : ∀ i, i < m → TableCodec.phi φ (a+i) j = (entry φ a m j i : ℤ) - 2^42 := by
    intro i hi
    rw [entry,ite_eq_left hi]
    rfl
  have word : pack s m (fun i => TableCodec.phi φ (a+i) j + offset) =
      ((digits s m (entry φ a m j) : ℕ) : ℤ) := by
    rw [cast_digits]
    refine pack_eq fun i hi => ?_
    rw [value i hi,offset]
    exact sub_add_cancel _ _
  have slice : cut s w a m = ((w.toNat >>> (s*a) % 2^(s*m) : ℕ) : ℤ) := rfl
  rw [Bool.eq_iff_iff]
  unfold quick
  simp only [strict_eq,forceList_eq]
  rw [rows_eq h.stride (by omega) (by omega) (by omega),field_eq h.stride hj,marks_eq size,
    squeeze_eq k hi (fun i => Nat.lt_of_lt_of_le (small i) le) rfl,digits_short size off,
    digits_short size off,Bool.and_eq_true,peakOK_iff small value,wordOK,Nat.beq_eq]
  change _ ∧ _ = (w.toNat >>> (s*a)) &&& (2^(s*m)-1) ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod,part,decide_eq_true_iff,build_spec,Prod.mk.injEq,word,slice,
    Int.natCast_inj]
  exact and_comm

/-! ### One block of all 26 columns at both strides -/

/-- `quick` for 26 columns and two stored words each. Rows, masks and marks are computed once. -/
def row (φ : Bank) (k : ℕ) (T W : ℕ → ℤ) (B : ℕ → ℕ) (a m : ℕ) : Bool :=
  strict (rows φ a m) fun R => strict (mask 1144 k 44) fun M =>
    strict (marks (units 1144 k) m) fun O => forceList (masks 152 1144 k) fun l =>
      forceList (masks 480 1144 k) fun l' => each (fun j =>
        strict (field R j M) fun F => strict (B j) fun b => and (peakOK F O b) (and
          (strict (T j).toNat fun w => wordOK 152 w a m (squeeze 152 1144 l F))
          (strict (W j).toNat fun w => wordOK 480 w a m (squeeze 480 1144 l' F)))) 26

theorem row_quick {k a m : ℕ} {T W : ℕ → ℤ} {B : ℕ → ℕ} (h : row φ k T W B a m = true) {j : ℕ}
    (hj : j < 26) :
    quick φ 152 k (T j) a m j (B j) = true ∧ quick φ 480 k (W j) a m j (B j) = true := by
  unfold row at h
  simp only [strict_eq,forceList_eq] at h
  have z := each_iff.mp h j hj
  rw [Bool.and_eq_true,Bool.and_eq_true] at z
  unfold quick
  simp only [strict_eq,forceList_eq]
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨z.1,z.2.1⟩,z.1,z.2.2⟩

/-- The checks of `PayBlocks` for one block of all 52 columns. -/
theorem row_parts (h : Shape φ) {k a m : ℕ} {T W : ℕ → ℤ} {B : ℕ → ℕ} (size : m ≤ 2^k)
    (short : m ≤ 1024) (here : a+m ≤ 16796) (ok : row φ k T W B a m = true) (j : Fin 26) :
    part 152 offset (fun i => TableCodec.phi φ i j.val) (T j.val) a m (B j.val : ℤ) = true ∧
      part 480 offset (fun i => TableCodec.phi φ i j.val) (W j.val) a m (B j.val : ℤ) = true := by
  have z := row_quick ok j.isLt
  rw [quick_eq h (by norm_num) (by norm_num) size short here j.isLt,
    quick_eq h (by norm_num) (by norm_num) size short here j.isLt] at z
  exact z

end FeatureColumns
