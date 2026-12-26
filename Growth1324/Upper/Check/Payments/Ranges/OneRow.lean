import Growth1324.Upper.Check.Payments.Ranges.Slots.TierConstants

/-! One row of a codec tier, reduced to its scalar rule, and one window of rows. -/
namespace PriceSlots
open Packed CloseRule PriceRange Folded Folded.Order Folded.Order.Arithmetic Signed Assembly
open SliceGuard
open TableCodec (Bank phi dotAt upAt wordOf rowOf checkpoint embed)

variable {φ M d c F : Bank} {k m : ℕ}

/-- Output `l` of row `z`. -/
def output (F : Bank) (m z l : ℕ) : ℤ := TableCodec.field F m (z/8) (z%8) (m+1+l)

/-- What a row may spend: its upward price, less one, less its rounded budget. -/
def slack (φ c F : Bank) (m z : ℕ) : ℤ :=
  rd 30 .up (upAt φ c (z/8) (z%8)) - 1 -
    rd 30 .up ((2^30-424128020) * TableCodec.field F m (z/8) (z%8) m)

/-- The rule of a row. The outputs are small, and their energy fits the slack. -/
def RowRule (φ c F : Bank) (m z : ℕ) : Prop :=
  (∀ l, l < m → (output F m z l).natAbs < 2^90) ∧ 1 ≤ slack φ c F m z ∧
    squares m (output F m z) ≤ (slack φ c F m z*2^20-2^18)^2

/-- The upward lane of a stored site is the budget digit of its record. -/
theorem budget_checkpoint (h : Outputs F) (i : ℕ) {r : ℕ} (hr : r < 8) :
    valueAt 192 ((2*m+1)*r+2*m) (2^161) (checkpoint F m i) = TableCodec.field F m i r m := by
  let g : Vec := fun j =>
    if j % (2*m+1) < m then TableCodec.field F m i (j/(2*m+1)) (j%(2*m+1))
    else if j % (2*m+1) = 2*m then TableCodec.field F m i (j/(2*m+1)) m else 0
  have b (j : ℕ) : |g j| ≤ 2^127 := by
    change |if j % (2*m+1) < m then TableCodec.field F m i (j/(2*m+1)) (j%(2*m+1))
      else if j % (2*m+1) = 2*m then TableCodec.field F m i (j/(2*m+1)) m else 0| ≤ 2^127
    split_ifs
    · exact field_range h _ _ _
    · exact field_range h _ _ _
    · norm_num
  have v : Fits 192 (8*(2*m+1)) fun j => g j + 2^161 := fun j _ => by
    have a := abs_le.mp (b j)
    have e : (2:ℤ)^127 + 2^161 < base 192 := by norm_num [base]
    have e' : (2:ℤ)^127 ≤ 2^161 := by norm_num
    constructor <;> linarith [a.1,a.2]
  have e : Encodes 192 (8*(2*m+1)) (2^161) g (checkpoint F m i) :=
    Int.toNat_of_nonneg (CloseRule.pack_nonneg v)
  have lane : ((2*m+1)*r+2*m) % (2*m+1) = 2*m := by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  have group : ((2*m+1)*r+2*m) / (2*m+1) = r := by
    rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
  rw [Packed.read e v (by nlinarith)]
  change (if ((2*m+1)*r+2*m) % (2*m+1) < m then _ else if _ then _ else _) = _
  rw [lane,group,ite_eq_right (by omega),ite_eq_left rfl]

/-- The word of the sums is the mirrored word of the outputs. -/
theorem row_word (z : ℕ) : (rowOf φ M d c F k m z).square.input =
    pack 192 (2*m) (mirror m (output F m z)) := by
  have e : (rowOf φ M d c F k m z).square.input = pack 192 (2*m+1) (fun j =>
      if j < m then output F m z j else if j < 2*m then output F m z (2*m-1-j) else 0) := rfl
  rw [e,append]
  have tail : pack 192 1 (fun i => if 2*m+i < m then output F m z (2*m+i)
      else if 2*m+i < 2*m then output F m z (2*m-1-(2*m+i)) else 0) = 0 := by
    simp [pack,show ¬ 2*m < m by omega]
  rw [tail,mul_zero,add_zero]
  refine pack_eq fun j hj => ?_
  unfold mirror
  split_ifs <;> rfl

/-- Under the size bounds, `squareRead` on the mirrored word returns twice the row energy. -/
theorem row_square (hm : 0 < m) (small : 2*m < 2^10) (z : ℕ)
    (h : ∀ l, l < m → (output F m z l).natAbs < 2^90) :
    squareRead 192 m (rowOf φ M d c F k m z).square.input (rowOf φ M d c F k m z).square.offsets =
      2 * squares m (output F m z) := by
  refine extract (w := 90) (high := 0) hm (by decide) h ?_ ?_ ?_
  · calc 2*m * 2^(2*90) < 2^10 * 2^(2*90) := Nat.mul_lt_mul_of_pos_right small (by positivity)
      _ ≤ 2^(192-1) := by norm_num
  · rw [row_word,mul_zero,add_zero]
  · have nn : Fits 192 (4*m-1) fun _ => 2^191 := fun _ _ => by norm_num [base]
    have e := Int.toNat_of_nonneg (CloseRule.pack_nonneg nn)
    rw [show 2*m+2*m-1 = 4*m-1 by omega]
    exact e.trans (pack_eq fun _ _ => by norm_num [base])

/-- What the packet must read for the rows of one tier. -/
structure RowCells (p : Gauge.Packet) (v : PayTab.TreeCache (Gauge.input p)) (t : Bool)
    (φ c F : Bank) : Prop where
  words : ∀ i, (p.sheets t).word i = checkpoint F (p.sheets t).m i.val
  features : ∀ i (j : Fin 26), PayTab.signed (Gauge.input p) v i j = phi φ i.val j.val
  upward : ∀ (r : Fin 8) (j : Fin 26), (p.sheets t).c r j = embed c (7*r.val) j

theorem upper_eq (i r : ℕ) :
    (∑ j : Fin 26, phi φ i j.val * embed c (7*r) j) = upAt φ c i r := by
  simp only [Fin.sum_univ_succ,embed,upAt,total,Fin.val_zero,Fin.val_succ]
  norm_num
  ring

theorem sheet_rows_window {s : Intake.Shape} (x : Intake.SheetData s)
    (offsets mask blank root : ℕ) (W : ℕ → ℕ) (ok : s.valid = true) (S : Gauge.Sheet)
    (e : S = Intake.sheet (sheetWith x φ M d c F offsets mask blank root W) ok) (o : Outputs F)
    (hm : 0 < S.m) (small : 2*S.m < 2^10) (hW : ∀ i, S.word i = checkpoint F S.m i.val)
    (upper : Fin 16796 → Fin 8 → ℤ) (hu : ∀ i r, upper i r = upAt φ c i.val r.val)
    (j : ℕ) (live : Graph.Binding.Mask.start j < 16796*8)
    (rule : ∀ z, z < 16796*8 → z/4096 = j → RowRule φ c F S.m z) :
    Sharded.window (PayAbsolute.onRow (Gauge.deck S) upper
      (PayAbsolute.patternAbs (RowSource.tier (Gauge.deck S)))) j = true := by
  refine (Sharded.window_iff _).mpr ⟨live,fun q hq => ?_⟩
  subst e
  obtain ⟨⟨r,i⟩,rfl⟩ := (BoundaryParts.rankRow 16796).surjective q
  have at_ : (BoundaryParts.rankRow 16796 (r,i)).val = r.val+8*i.val := rfl
  obtain ⟨cap,one,energy⟩ := rule _ (Fin.isLt _) hq
  rw [at_] at cap one energy
  have site : (r.val+8*i.val)/8 = i.val := by omega
  have res : (r.val+8*i.val)%8 = r.val := by omega
  rw [PayAbsolute.pattern_eq]
  unfold PayAbsolute.onRow
  dsimp only
  rw [sheet_rows,Equiv.symm_apply_apply,at_]
  dsimp only
  have budget := budget_checkpoint (m := s.m) o i.val r.isLt
  have hd : digit (Gauge.deck (Intake.sheet
      (sheetWith x φ M d c F offsets mask blank root W) ok)).pack
      ((Gauge.deck (Intake.sheet (sheetWith x φ M d c F offsets mask blank root W) ok)).word i)
      (index (Gauge.deck (Intake.sheet
        (sheetWith x φ M d c F offsets mask blank root W) ok)).pack (2*s.m) r) =
      TableCodec.field F s.m i.val r.val s.m :=
    (congrArg (valueAt 192 ((2*s.m+1)*r.val+2*s.m) (2^161)) (hW i)).trans budget
  have token (u : ℤ) : scaledToken u = (2^30-424128020)*u := by
    rw [scaledToken]
    norm_num [Packed.Q]
  have sq := row_square (φ := φ) (M := M) (d := d) (c := c) (F := F) (k := s.k) hm small
    (r.val+8*i.val) cap
  unfold slack at one energy
  rw [site,res] at one energy
  unfold ceilPair
  dsimp only
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
  · refine point_ok (t := 30) (count := 1) (o := .up)
      (f := fun _ => upAt φ c ((r.val+8*i.val)/8) ((r.val+8*i.val)%8)) Nat.zero_lt_one ?_
    rw [site,res]
    exact (hu i r).symm
  · refine point_ok (t := 30) (count := 1) (o := .up) (f := fun _ => (2^30-424128020) *
      TableCodec.field F s.m ((r.val+8*i.val)/8) ((r.val+8*i.val)%8) s.m) Nat.zero_lt_one ?_
    rw [site,res]
    exact ((congrArg scaledToken hd).trans (token _)).symm
  · have value : rd 30 .up (upper i r) - 1 - rd 30 .up (scaledToken
        (digit (Gauge.deck (Intake.sheet
          (sheetWith x φ M d c F offsets mask blank root W) ok)).pack
          ((Gauge.deck (Intake.sheet (sheetWith x φ M d c F offsets mask blank root W) ok)).word i)
          (index (Gauge.deck (Intake.sheet
            (sheetWith x φ M d c F offsets mask blank root W) ok)).pack (2*s.m) r))) =
        rd 30 .up (upAt φ c i.val r.val) - 1 -
          rd 30 .up ((2^30-424128020) * TableCodec.field F s.m i.val r.val s.m) := by
      rw [hu,hd,token]
    refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
    · rw [PayAbsolute.whole_eq]
      refine decide_eq_true ⟨rfl,?_,?_⟩
      · refine (row_word _).trans ?_
        change _ = pack 192 (2*s.m) (mirror s.m (output F s.m (r.val+8*i.val))) +
          base (192*(2*s.m)) * 0
        rw [mul_zero,add_zero]
        rfl
      · have nn : Fits 192 (4*s.m-1) fun _ => 2^191 := fun _ _ => by norm_num [base]
        have e := Int.toNat_of_nonneg (CloseRule.pack_nonneg nn)
        change _ = pack 192 (2*s.m+2*s.m-1) fun _ => base (192-1)
        rw [show 2*s.m+2*s.m-1 = 4*s.m-1 by omega]
        exact e.trans (pack_eq fun _ _ => by norm_num [base])
    · refine decide_eq_true ⟨?_,?_⟩
      · exact one.trans_eq value.symm
      · refine sq.le.trans ?_
        have a := congrArg (fun y : ℤ => 2*(y*2^20-2^18)^2) value
        exact (mul_le_mul_of_nonneg_left energy (by norm_num)).trans_eq a.symm

/-- One window of rows of a tier, from the scalar rule of the rows that it owns. -/
theorem rows_window {p : Gauge.Packet} {t : Bool} (h : Form p t φ M d c F)
    (v : PayTab.TreeCache (Gauge.input p)) (o : Outputs F) (cells : RowCells p v t φ c F)
    (hm : 0 < (p.sheets t).m) (small : 2*(p.sheets t).m < 2^10) (j : ℕ)
    (live : Graph.Binding.Mask.start j < 16796*8)
    (rule : ∀ z, z < 16796*8 → z/4096 = j → RowRule φ c F (p.sheets t).m z) :
    PayBranch.run (Gauge.bundle p) v t (.points .rows) j = true :=
  sheet_rows_window h.rest h.offsets h.mask h.blank h.root h.close h.valid (p.sheets t) h.sheet o
    hm small cells.words _ (fun i r => by
      rw [← upper_eq]
      exact Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) (cells.features i j)
        (cells.upward r j)) j live rule

end PriceSlots
