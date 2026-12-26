import Growth1324.Upper.Check.Payments.Sites.WalkTest
import Growth1324.Upper.Check.Production.RealTables
import Growth1324.Upper.Data.Labels.FirstChunk

/-! The basis and label 1 at every site, on the stored feature table.

`rowOK` is one test on the 26 fields of a row. It adds up natural numbers: the size of the signed
fields, the sum of the row, and its product with the biased fields of label 1. `row_sound` turns
it into the two tests of `PayCheck.base`. A window is cut out of the joined feature table once
and halved twelve times, so no site shifts the whole table.

`base_window` assumes a live window and a passing sweep for the real packet. Its label premise says record 0 of the
label file is the stored one. -/

namespace PaySites
open ExactGap FreeRound PacketJoin
open P9Leaf (force each field fld)
open Decode (force_eq field_def nested field_join field_cut field_shift lane_lt)

-- Rows have 1144 bits and labels 1664. The default limit of the elaborator is 256.
set_option exponentiation.threshold 2000

noncomputable section

/-! ### One row -/

/-- The sum of `f` below `n`. -/
def tally (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => Nat.add s (f i)) n

theorem tally_succ (f : ℕ → ℕ) (n : ℕ) : tally f (n+1) = tally f n + f n := rfl

theorem tally_cast (f : ℕ → ℕ) (n : ℕ) : (tally f n : ℤ) = ∑ i ∈ Finset.range n, (f i : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ,← ih,tally_succ,Nat.cast_add]

/-- The distance of a field from the zero of the features. -/
def off (f : ℕ) : ℕ := Nat.add (Nat.sub f 4398046511104) (Nat.sub 4398046511104 f)

theorem off_cast (f : ℕ) : (off f : ℤ) = |(f : ℤ) - 2^42| := by
  have e : off f = (f-4398046511104) + (4398046511104-f) := rfl
  rcases le_total (4398046511104 : ℤ) f with h | h
  · rw [abs_of_nonneg (by omega),e]
    omega
  · rw [abs_of_nonpos (by omega),e]
    omega

/-- **One site.** `u` holds the biased fields of label 1, `A` is their sum, `w` is the row. -/
def rowOK (u A w : ℕ) : Bool :=
  and (Nat.beq (field 44 w 0) 5497558138880)
    (and (each (fun j => Nat.ble 4398046511104 (field 44 w (Nat.add 20 j))) 6)
      (and (Nat.ble (tally (fun j => force (field 44 w (Nat.succ j)) off) 19) 4398046511104)
        (Nat.ble (Nat.add (Nat.pow 2 80) (Nat.add (Nat.mul (Nat.pow 2 42) A)
            (Nat.mul (Nat.pow 2 63) (tally (field 44 w) 26))))
          (Nat.add (tally (fun j => Nat.mul (field 64 u j) (field 44 w j)) 26)
            (Nat.mul 26 (Nat.pow 2 105))))))

theorem expand (a f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((a i : ℤ) - 2^63) * ((f i : ℤ) - 2^42) =
      (tally (fun i => a i * f i) n : ℤ) - 2^42 * (tally a n : ℤ) - 2^63 * (tally f n : ℤ) +
        n * 2^105 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,tally_succ,tally_succ,tally_succ]
    push_cast
    ring

theorem row_sound {u w : ℕ} {L φ : Vec}
    (label : ∀ j : Fin 26, L j = (field 64 u j.val : ℤ) - 2^63)
    (row : ∀ j : Fin 26, φ j = (field 44 w j.val : ℤ) - 2^42)
    (ok : rowOK u (tally (field 64 u) 26) w = true) :
    basisOK φ 2 = true ∧ PayCheck.bangOK (dot L φ) = true := by
  unfold rowOK at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨one,high,size,bang⟩ := ok
  have one : field 44 w 0 = 5497558138880 := Nat.eq_of_beq_eq_true one
  have size : tally (fun j => force (field 44 w (j+1)) off) 19 ≤ 4398046511104 :=
    Nat.le_of_ble_eq_true size
  have bang : 2^80 + (2^42 * tally (field 64 u) 26 + 2^63 * tally (field 44 w) 26) ≤
      tally (fun j => field 64 u j * field 44 w j) 26 + 26*2^105 := Nat.le_of_ble_eq_true bang
  constructor
  · refine decide_eq_true ⟨?_,fun j hj => ?_,?_⟩
    · rw [row]
      change (field 44 w 0 : ℤ) - 2^42 = 1099511627776
      rw [one]
      norm_num
    · have h := Nat.le_of_ble_eq_true (Decode.each_iff.mp high (j.val-20) (by omega))
      have e : Nat.add 20 (j.val-20) = j.val := by
        change 20 + (j.val-20) = j.val
        omega
      rw [e] at h
      rw [row]
      omega
    · let g : ℕ → ℤ := fun i => if i = 0 then -(1099511627776 * 2 * 1099511627776)
        else if i < 20 then 549755813888 * |(field 44 w i : ℤ) - 2^42| else 0
      have e : ∑ j, error φ 2 j = ∑ j : Fin 26, g j.val := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold error
        by_cases z : j = 0
        · subst z
          rw [ite_eq_left rfl,row]
          change -(1099511627776 * 2 * ((field 44 w 0 : ℤ) - 2^42)) = _
          rw [one]
          change _ = -(1099511627776 * 2 * 1099511627776 : ℤ)
          norm_num
        · have nz : j.val ≠ 0 := fun h => z (Fin.ext h)
          rw [ite_eq_right z,row]
          change _ = if j.val = 0 then _ else _
          rw [ite_eq_right nz]
          rfl
      rw [e,Fin.sum_univ_eq_sum_range g 26,Finset.sum_range_add g 20 6,
        Finset.sum_range_succ' g 19]
      have tail : ∑ x ∈ Finset.range 6, g (20+x) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        change (if 20+x = 0 then _ else if 20+x < 20 then _ else (0 : ℤ)) = 0
        rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      have mid : ∑ x ∈ Finset.range 19, g (x+1) =
          549755813888 * (tally (fun j => force (field 44 w (j+1)) off) 19 : ℤ) := by
        rw [tally_cast,Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have lt := Finset.mem_range.mp hx
        change (if x+1 = 0 then _ else if x+1 < 20 then _ else (0 : ℤ)) = _
        rw [ite_eq_right (by omega),ite_eq_left (by omega),force_eq,off_cast]
      have start : g 0 = -(1099511627776 * 2 * 1099511627776) := rfl
      rw [tail,mid,start]
      generalize tally (fun j => force (field 44 w (j+1)) off) 19 = V at size ⊢
      omega
  · refine decide_eq_true ?_
    have e : dot L φ = ∑ j : Fin 26, (fun i : ℕ =>
        ((field 64 u i : ℤ) - 2^63) * ((field 44 w i : ℤ) - 2^42)) j.val :=
      Finset.sum_congr rfl fun j _ => by rw [label,row]
    rw [e,Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      ((field 64 u i : ℤ) - 2^63) * ((field 44 w i : ℤ) - 2^42)) 26,expand]
    change (1099511627776 : ℤ)^2 ≤ _
    generalize tally (fun j => field 64 u j * field 44 w j) 26 = D at bang ⊢
    generalize tally (field 64 u) 26 = A at bang ⊢
    generalize tally (field 44 w) 26 = S at bang ⊢
    push_cast
    omega

/-! ### Halving -/

/-- `p` on the `2^k` rows of 1144 bits in `w`, numbered from `a`. -/
def halves (p : ℕ → ℕ → Bool) (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) p
    (fun k go a w => force (Nat.mul 1144 (Nat.pow 2 k)) fun s =>
      and (force (Nat.mod w (Nat.pow 2 s)) fun v => go a v)
        (force (Nat.shiftRight w s) fun v => force (Nat.add a (Nat.pow 2 k)) fun b => go b v)) k

theorem halves_succ (p : ℕ → ℕ → Bool) (k a w : ℕ) : halves p (k+1) a w =
    (halves p k a (Nat.mod w (2^(1144*2^k))) &&
      halves p k (a+2^k) (Nat.shiftRight w (1144*2^k))) := by
  change force (1144*2^k) (fun s => and (force (Nat.mod w (2^s)) fun v => halves p k a v)
    (force (Nat.shiftRight w s) fun v => force (a+2^k) fun b => halves p k b v)) = _
  rw [force_eq,force_eq,force_eq,force_eq]

theorem halves_sound {p : ℕ → ℕ → Bool} {k a w : ℕ} (lt : w < 2^(1144*2^k))
    (ok : halves p k a w = true) {r : ℕ} (h : r < 2^k) : p (a+r) (field 1144 w r) = true := by
  induction k generalizing a w r with
  | zero =>
    obtain rfl : r = 0 := by omega
    have e : field 1144 w 0 = w := by
      rw [pow_zero,Nat.mul_one] at lt
      rw [field_def,Nat.mul_zero,Nat.shiftRight_zero,Nat.mod_eq_of_lt lt]
    rw [e]
    exact ok
  | succ k ih =>
    rw [halves_succ,Bool.and_eq_true] at ok
    have d : 1144*2^(k+1) = 1144*2^k + 1144*2^k := by rw [pow_succ]; omega
    by_cases c : r < 2^k
    · have t := ih (Nat.mod_lt _ (Nat.two_pow_pos _)) ok.1 c
      have cut := field_cut (S := 1144*2^k) (t := 1144) (w := w) (j := r) (by omega)
      exact (congrArg (p (a+r)) cut).symm.trans t
    · have small : Nat.shiftRight w (1144*2^k) < 2^(1144*2^k) := by
        change w >>> (1144*2^k) < _
        rw [Nat.shiftRight_eq_div_pow]
        refine Nat.div_lt_of_lt_mul ?_
        rwa [← pow_add,← d]
      have t := ih small ok.2 (r := r-2^k) (by rw [pow_succ] at h; omega)
      rw [field_shift] at t
      have e : 2^k + (r-2^k) = r := by omega
      rwa [Nat.add_assoc,e] at t

/-! ### The feature table as one number -/

/-- A field of a joined table is the field of its part. -/
theorem joined {S per n : ℕ} {f : ℕ → ℕ} (e : S = 44*per) (pos : 0 < per)
    (small : ∀ i, i < n → f i < 2^S) {k : ℕ} (h : k < per*n) :
    (f (k/per) >>> (44*(k%per))) % 2^44 = field 44 (Decode.join S f n) k := by
  have m := Nat.mod_lt k pos
  have part : k/per < n := Nat.div_lt_of_lt_mul h
  rw [← field_join small part]
  have t := nested (S := S) (t := 44) (w := Decode.join S f n) (a := k/per) (j := k%per)
    (by omega)
  refine t.trans ?_
  have at_ : S*(k/per) + 44*(k%per) = 44*k := by
    rw [e,Nat.mul_assoc,← Nat.mul_add,Nat.div_add_mod]
  rw [at_]
  rfl

def part (p : ℕ) : ℕ := _root_.Tables.phi.parts.get 0 2 p

/-- All features. -/
def whole : ℕ := Decode.join 8388600 part 3

/-- The first `n` parts have at most `S` bits. -/
def slim (S n : ℕ) (f : ℕ → ℕ) : Bool := each (fun p => Nat.blt (f p) (Nat.pow 2 S)) n

theorem parts_small : slim 8388600 3 part = true := by decide +kernel

/-- The same with the size of the parts as a test. -/
theorem joined_test {S per n : ℕ} {f : ℕ → ℕ} (e : S = 44*per) (pos : 0 < per)
    (small : slim S n f = true) {k : ℕ} (h : k < per*n) :
    (f (k/per) >>> (44*(k%per))) % 2^44 = field 44 (Decode.join S f n) k :=
  joined e pos (fun i hi => Nat.blt_eq.mp (Decode.each_iff.mp small i hi)) h

theorem nat_whole {k : ℕ} (h : k < 436696) : _root_.Tables.phi.nat k = field 44 whole k := by
  have t := joined_test (S := 8388600) (per := 190650) (n := 3) (f := part) (by norm_num)
    (by norm_num) parts_small (k := k) (by omega)
  refine Eq.trans ?_ t
  exact ite_eq_left h

/-- Field `c` of row `i` of any word of rows. -/
theorem row_field (W i : ℕ) {c : ℕ} (h : c < 26) :
    field 44 (field 1144 W i) c = field 44 W (26*i+c) := by
  rw [nested (by omega)]
  have e : 1144*i + 44*c = 44*(26*i+c) := by omega
  rw [e]
  rfl

theorem block_row (W k j : ℕ) {r : ℕ} (h : r < 2^k) :
    field 1144 (field (1144*2^k) W j) r = field 1144 W (2^k*j+r) := by
  rw [nested (by have := Nat.mul_le_mul_left 1144 (Nat.succ_le_of_lt h); omega)]
  have e : 1144*2^k*j + 1144*r = 1144*(2^k*j+r) := by rw [Nat.mul_add,Nat.mul_assoc]
  rw [e,← field_def]

/-! ### Sweeps -/

/-- Record 0 of the label file: 26 numbers of 64 bits. -/
def labelRow : ℕ := field 1664 PayInputs.label0 0

/-- The test of row `i`. Rows past the end are skipped, and only those. -/
def baseOK (u A i w : ℕ) : Bool := or (Nat.ble 16796 i) (rowOK u A w)

/-- Block `j` of `2^k` sites, with label row `l` and feature table `W`. -/
def baseSweep (l W k j : ℕ) : Bool :=
  force (Decode.bias l) fun u => force (tally (field 64 u) 26) fun A =>
    force (field (Nat.mul 1144 (Nat.pow 2 k)) W j) fun w =>
      force (Nat.mul (Nat.pow 2 k) j) fun a => halves (baseOK u A) k a w

theorem sweep_row {l W k j : ℕ} (ok : baseSweep l W k j = true) {i : ℕ} (lt : i < 16796)
    (lo : 2^k*j ≤ i) (hi : i < 2^k*j+2^k) :
    rowOK (Decode.bias l) (tally (field 64 (Decode.bias l)) 26) (field 1144 W i) = true := by
  unfold baseSweep at ok
  rw [force_eq,force_eq,force_eq,force_eq] at ok
  have t := halves_sound (lane_lt _ _ _) ok (r := i-2^k*j) (by omega)
  have b := block_row W k j (r := i-2^k*j) (by omega)
  have e : 2^k*j + (i-2^k*j) = i := by omega
  rw [e] at b
  have a : Nat.mul (Nat.pow 2 k) j + (i-2^k*j) = i := e
  rw [a] at t
  unfold baseOK at t
  have no : Nat.ble 16796 i = false :=
    Bool.eq_false_iff.mpr fun c => absurd (Nat.le_of_ble_eq_true c) (Nat.not_le.mpr lt)
  rw [no] at t
  rw [← b]
  exact t

/-! ### The tests of the packet -/

/-- The features that the payment reads are the stored ones. -/
theorem feature_eq (X : PacketJoin.Tables) (i : Fin 16796) (j : Fin 26) :
    (GlobalCheck.payBook (input X).data).φ i j = TableCodec.phi X.φ i.val j.val := by
  change ((features X (SiteIndex.rank (SiteIndex.unrank i)).val)[j.val]?.getD 0 : ℤ) - 2^42 = _
  rw [SiteIndex.rankUnrank]
  unfold features TableCodec.natRow TableCodec.phi
  rw [List.getElem?_map,List.getElem?_range j.isLt]
  rfl

variable {Y : PacketJoin.Tables}

/-- **The unchanged test of the packet at one site.** -/
theorem base_site (lab : Y.files.label.get 208 0 = labelRow) (i : Fin 16796)
    (ok : rowOK (Decode.bias labelRow) (tally (field 64 (Decode.bias labelRow)) 26)
      (field 1144 whole i.val) = true) :
    PayCheck.base (GlobalCheck.payBook (input (real Y)).data) i = true := by
  have t := row_sound (L := (GlobalCheck.payBook (input (real Y)).data).label 1)
    (φ := (GlobalCheck.payBook (input (real Y)).data).φ i) (fun j => ?_) (fun j => ?_) ok
  · unfold PayCheck.base
    rw [Bool.and_eq_true]
    exact t
  · change Decode.i64 (Y.files.label.get 208 0) j.val = _
    rw [lab,← Decode.bias_fld labelRow j.isLt]
    exact Int.subNatNat_eq_coe
  · rw [feature_eq,row_field _ _ j.isLt,← nat_whole (by have := i.isLt; omega)]
    rfl

/-- Production form of `Checks.base`, window `j`. -/
theorem base_window (lab : Y.files.label.get 208 0 = labelRow) {j : ℕ}
    (live : 4096*j < 16796) (ok : baseSweep labelRow whole 12 j = true) :
    PayShard.foundation (input (real Y)) j = true := by
  refine (Sharded.window_iff (n := 16796) _).mpr ⟨live,fun i hi => base_site lab i ?_⟩
  exact sweep_row ok i.isLt (by omega) (by omega)

/-- In the fixed form of the files the premise is one chunk of the label file. -/
theorem label_of {T : Trees} (h : T.label.get 0 7 0 = PayInputs.label0) :
    T.files.label.get 208 0 = labelRow := by
  have e : T.files.label.chunk (Nat.div 0 64) = T.label.get 0 7 0 := by
    change force (Nat.div 0 64) (fun k => T.label.get 0 7 k) = _
    have z : Nat.div 0 64 = 0 := rfl
    rw [force_eq,z]
  change field (Nat.mul 8 208) (T.files.label.chunk (Nat.div 0 64)) (Nat.mod 0 64) = _
  rw [e,h]
  rfl

end

end PaySites
