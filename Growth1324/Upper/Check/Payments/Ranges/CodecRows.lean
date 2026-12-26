import Growth1324.Upper.Check.Contours.Close.ComputedPlan
import Growth1324.Upper.Check.Contours.Close.CloseChecks
import Growth1324.Upper.Check.Receipts.Evidence
import Growth1324.Upper.Check.Walks.BranchPayments

/-! The range checks of a tier whose rows are the codec's rows.

A codec row packs its words from its own fields, so the source check has nothing left but the
room of each field, and that follows from the widths of the banks. A slot check comes down to
one scalar equation and one size limit between the stored outputs and the direct matrix. -/
namespace PriceRange
open Packed Folded Folded.Order Folded.Order.Arithmetic Signed Assembly SliceGuard
open TableCodec (Bank dotAt upAt wordOf modes field rowOf checkpoint)
open CloseRule (Widths feature_range int_range coef_range near_lane up_lane sheetWith)

variable {t count k m : ℕ} {f : Vec} {o : Mode} {φ M d c F : Bank}

/-! ## Words -/

theorem cell_in {j : ℕ} (h : j < count) : RowSource.cell (wordOf t count f o) j = (f j,o) := by
  unfold RowSource.cell
  rw [dite_eq_left (show j < (wordOf t count f o).count from h)]
  exact PayTab.get_vec _ _

theorem word_ok (ht : t ≤ 190) (hf : ∀ j, j < count → |f j| + base t ≤ 2^191) :
    SliceGuard.check (RowSource.view (wordOf t count f o)) = true := by
  have e : base t * 2^(191-t) = 2^191 := by
    unfold base
    push_cast
    rw [← pow_add,show t+(191-t) = 191 by omega]
    norm_num
  have top : (2:ℤ)^191 + 2^191 = base 192 := by norm_num [base]
  have d := offset_lt t o
  have wide : base t ≤ base 192 := by
    unfold base
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : t ≤ 192)
  have nn : Fits 192 count fun _ => delta t o := fun _ _ => ⟨d.1,d.2.trans_le wide⟩
  have fields {j : ℕ} (h : j < count) : (RowSource.view (wordOf t count f o)).fields j = f j :=
    congrArg Prod.fst (cell_in h)
  have mode {j : ℕ} (h : j < count) : (RowSource.view (wordOf t count f o)).modes j = o :=
    congrArg Prod.snd (cell_in h)
  have b (j : ℕ) (h : j < count) := abs_le.mp (show |f j| ≤ 2^191 - base t by linarith [hf j h])
  have p := base_pos t
  refine (check_iff _).mpr ⟨show t < 192 by omega,pack_eq fun j h => (fields h).symm,rfl,?_,rfl,
    decide_eq_true fun j => ?_,decide_eq_true fun j => ?_⟩
  · exact (Int.toNat_of_nonneg (CloseRule.pack_nonneg nn)).trans
      (pack_eq fun j h => by rw [mode h]; rfl)
  · change 0 ≤ (RowSource.view (wordOf t count f o)).fields j.val + base t * 2^(191-t) ∧
      (RowSource.view (wordOf t count f o)).fields j.val + base t * 2^(191-t) < base 192
    rw [fields j.isLt,e]
    constructor <;> linarith [(b j.val j.isLt).1,(b j.val j.isLt).2]
  · change 0 ≤ (RowSource.view (wordOf t count f o)).fields j.val +
        delta t ((RowSource.view (wordOf t count f o)).modes j.val) + base t * 2^(191-t) ∧
      (RowSource.view (wordOf t count f o)).fields j.val +
        delta t ((RowSource.view (wordOf t count f o)).modes j.val) + base t * 2^(191-t) < base 192
    rw [fields j.isLt,mode j.isLt,e]
    constructor <;> linarith [(b j.val j.isLt).1,(b j.val j.isLt).2,d.1,d.2]

theorem point_ok {l : ℕ} {z : ℤ} (h : l < count) (e : f l = z) :
    point (select (RowSource.view (wordOf t count f o)) l) o z = true := by
  have a := cell_in (t := t) (f := f) (o := o) h
  exact decide_eq_true ⟨h,congrArg Prod.snd a,(congrArg Prod.fst a).trans e⟩

/-! ## Sources -/

theorem dot_room (w : Widths φ M c) (hk : k ≤ 26) (i r : ℕ) {l : ℕ} (hl : l < m) :
    |dotAt φ M k i r l| + base 60 ≤ 2^191 := by
  rw [← near_lane (c := c) hk hl]
  have h := CloseRule.bound (K := 26) (x := CloseRule.feature φ i) (p := 2^42)
    (c := fun q _ => CloseRule.coef M c k m r q l) 0
    (fun q _ => feature_range w i q) (by positivity) fun q _ => coef_range w k m r q l
  have e : ((26 : ℕ) : ℤ) * (2^44 * 2^127) + base 60 ≤ 2^191 := by norm_num [base]
  unfold CloseRule.exact at h
  linarith

theorem up_room (w : Widths φ M c) (i r : ℕ) : |upAt φ c i r| + base 30 ≤ 2^191 := by
  have h := CloseRule.bound (K := 26) (x := CloseRule.feature φ i) (p := 2^42)
    (c := fun q _ => CloseRule.coef M c 0 0 r q 0) 0
    (fun q _ => feature_range w i q) (by positivity) fun q _ => coef_range w 0 0 r q 0
  have u := up_lane (φ := φ) (M := M) (c := c) (k := 0) (m := 0) (i := i) (r := r)
  have e : ((26 : ℕ) : ℤ) * (2^44 * 2^127) + base 30 ≤ 2^191 := by norm_num [base]
  unfold CloseRule.exact at h
  rw [Nat.mul_zero] at u
  rw [u,abs_mul,abs_of_pos (by positivity : (0:ℤ) < 2^30)] at h
  have pos := abs_nonneg (upAt φ c i r)
  linarith

/-- The widths of the stored outputs. -/
structure Outputs (F : Bank) : Prop where
  stride : F.stride = 128
  bias : F.bias = 2^127

theorem field_range (h : Outputs F) (i r j : ℕ) : |field F m i r j| ≤ 2^127 :=
  int_range F (s := 127) h.stride h.bias _

theorem token_room (h : Outputs F) (i r j : ℕ) :
    |(2^30-424128020) * field F m i r j| + base 30 ≤ 2^191 := by
  have a := field_range (m := m) h i r j
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℤ) < 2^30-424128020)]
  have b : (2^30-424128020 : ℤ) * 2^127 + base 30 ≤ 2^191 := by norm_num [base]
  linarith

/-- Given the bank widths, output format and `k ≤ 26`, every codec row passes the source check without evaluating fields. -/
theorem row_ok (w : Widths φ M c) (wd : Widths φ d c) (h : Outputs F) (hk : k ≤ 26) (z : ℕ) :
    RowSource.rowCheck (rowOf φ M d c F k m z) = true := by
  have near := word_ok (t := 60) (count := m) (o := .nearest) (by decide) fun j hj =>
    dot_room w hk (z/8) (z%8) hj
  have dot := word_ok (t := 60) (count := m) (o := .nearest) (by decide) fun j hj =>
    dot_room wd hk (z/8) (z%8) hj
  have token := word_ok (t := 30) (count := m) (o := .nearest) (by decide) fun j _ =>
    token_room (m := m) h (z/8) (z%8) j
  have small (x : ℤ) (hx : |x| ≤ 2^127) : |x| + base 0 ≤ 2^191 := by
    have e : (2:ℤ)^127 + base 0 ≤ 2^191 := by norm_num [base]
    linarith
  have sum := word_ok (t := 0) (count := 2*m+1) (o := .nearest)
    (f := fun j => if j < m then field F m (z/8) (z%8) (m+1+j)
      else if j < 2*m then field F m (z/8) (z%8) (m+1+(2*m-1-j)) else 0) (by decide)
    fun j _ => small _ (by
      split_ifs
      · exact field_range h _ _ _
      · exact field_range h _ _ _
      · norm_num)
  have value := word_ok (t := 30) (count := 1) (o := .up) (f := fun _ => upAt φ c (z/8) (z%8))
    (by decide) fun _ _ => up_room w (z/8) (z%8)
  have back := word_ok (t := 30) (count := 1) (o := .up)
    (f := fun _ => (2^30-424128020) * field F m (z/8) (z%8) m) (by decide) fun _ _ =>
      token_room (m := m) h (z/8) (z%8) m
  unfold RowSource.rowCheck
  refine Bool.and_eq_true_iff.mpr ⟨?_,Bool.and_eq_true_iff.mpr ⟨value,back⟩⟩
  split
  · exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨near,dot⟩,Bool.and_eq_true_iff.mpr ⟨token,sum⟩⟩
  · rfl

/-! ## The packet -/

/-- One tier has the codec rows and plan, with a valid shape and `t = 30`. -/
structure Form (p : Gauge.Packet) (t : Bool) (φ M d c F : Bank) where
  shape : Intake.Shape
  valid : shape.valid = true
  rest : Intake.SheetData shape
  offsets : ℕ
  mask : ℕ
  blank : ℕ
  root : ℕ
  close : ℕ → ℕ
  sheet : p.sheets t =
    Intake.sheet (sheetWith rest φ M d c F offsets mask blank root close) valid

theorem sheet_rows {s : Intake.Shape} (x : Intake.SheetData s) (offsets mask blank root : ℕ)
    (W : ℕ → ℕ) (ok : s.valid = true) (i : Fin (16796*8)) :
    (Gauge.deck (Intake.sheet (sheetWith x φ M d c F offsets mask blank root W) ok)).table.get i =
      rowOf φ M d c F s.k s.m i.val :=
  PayTab.get_vec _ _

/-- All 33 source windows of a tier. -/
theorem sources_full {p : Gauge.Packet} {t : Bool} (h : Form p t φ M d c F)
    (v : PayTab.TreeCache (Gauge.input p)) (w : Widths φ M c) (wd : Widths φ d c)
    (o : Outputs F) : PayBranch.Full (Gauge.bundle p) v t .sources := by
  have hk : h.shape.k ≤ 26 := by
    simpa using Fintype.card_le_of_embedding (h.shape.pick (Bool.and_eq_true_iff.mp h.valid).1)
  have all (S : Gauge.Sheet) (e : S = Intake.sheet
      (sheetWith h.rest φ M d c F h.offsets h.mask h.blank h.root h.close) h.valid)
      (i : Fin (16796*8)) : RowSource.testSource (Gauge.deck S) i = true := by
    subst e
    exact (congrArg RowSource.rowCheck (sheet_rows ..)).trans (row_ok w wd o hk i.val)
  intro j
  exact (Sharded.window_iff _).mpr ⟨BoundaryParts.live.mp j.isLt,fun i _ => all _ h.sheet i⟩

end PriceRange
