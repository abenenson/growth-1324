import Growth1324.Upper.Check.Production.Join.BasisField
import Growth1324.Upper.Check.Payments.Ranges.BankPresence
import Growth1324.Upper.Check.Payments.Ranges.Slots.CoarseBank
import Growth1324.Upper.Check.Payments.Ranges.Slots.FineBank
import Growth1324.Upper.Check.SiteWalk.Cells.TierRows

/-! The premises `Form`, `Cells` and `RowCells` of the price ranges, for the packet itself.

The first two hold for every `X`. The third needs the upward banks, which `up_same` compares with
the coefficient file. The direct matrix is stored twice, in one part and in parts of whole lanes.
`coarse_words` and `fine_words` compare the two part by part. -/

namespace RealTables
open PacketJoin PriceSlots
open TableCodec (Bank)
open PayTab (Tab)

noncomputable section

/-! ## Forms that hold for every packet -/

variable (X : PacketJoin.Tables) (t : Bool)

/-- **`Form`:** each tier of the packet has the rows of the codec. -/
def range_form : PriceRange.Form (packet X) t X.φ (X.tier t).close (X.tier t).direct
    (X.tier t).up (X.tier t).fold where
  shape := dims t
  valid := Decode.shape_valid t
  rest := Decode.sheet X.files t (restTier X t)
  offsets := (X.tier t).offsets
  mask := (X.tier t).mask
  blank := (X.tier t).blank
  root := (X.tier t).root
  close := closeWord X t
  sheet := rfl

theorem pick_col (j : Fin (dims t).k) : (dims t).atCol j = j.val := by
  change (List.range (dims t).k)[j.val]?.getD 26 = j.val
  rw [List.getElem?_range j.isLt]
  rfl

theorem lane_out (l : Fin (dims t).m) : (dims t).atLane l = l.val := by
  change (List.range (dims t).m)[l.val]?.getD _ = l.val
  rw [List.getElem?_range l.isLt]
  rfl

theorem matrix_at (q : ℕ) (hq : q < (dims t).m*(8*(dims t).k)) :
    (mat X t).rounded.get (0,0) (Nat.log2 ((dims t).m*(8*(dims t).k))+1) q =
      ((X.tier t).close.int q,(X.tier t).direct.int q) := by
  have lt : q < 2^(Nat.log2 ((dims t).m*(8*(dims t).k))+1) := hq.trans Nat.lt_log2_self
  change (Tab.fill (fun p => ((X.tier t).close.int p,(X.tier t).direct.int p))
    (Nat.log2 ((dims t).m*(8*(dims t).k))+1) 0).get (0,0) _ q = _
  rw [Tab.read,ite_eq_left lt,Nat.zero_add]

/-- **`Cells`:** what a slot reads. -/
theorem range_cells : PriceRange.Cells (packet X) (cache X) t X.φ (X.tier t).close
    (X.tier t).direct (X.tier t).fold where
  outputs r i l := by
    have e : ((dims t).flat ((dims t).idx (Bool.and_eq_true_iff.mp (Decode.shape_valid t)).2
        l)).val = l.val := ((dims t).readLane _ l).trans (lane_out t l)
    exact congrArg (fun n => TableCodec.field (X.tier t).fold (dims t).m i.val r.val
      ((dims t).m+1+n)) e
  words _ := rfl
  bits := rfl
  features i j := (signed_phi X i _).trans (congrArg (TableCodec.phi X.φ i.val) (pick_col t j))
  matrix q := by cases t <;> exact matrix_at X _ q.val q.isLt

/-! ## The upward rows of the real packet -/

variable (Y : PacketJoin.Tables)

theorem upward_row (r : Fin 8) (j : Fin 26) :
    ((packet (real Y)).sheets t).c r j = TableCodec.embed ((real Y).tier t).up (7*r.val) j := by
  have hr := r.isLt
  have hj := j.isLt
  have same (n : ℕ) (hn : n < 56) : Decode.two 64 (Decode.mapU (real Y).files (Decode.mapV t+n)) =
      ((real Y).tier t).up.int n := (up_same Y t hn).symm
  change Decode.two 64 (Decode.embed (real Y).files (Decode.mapV t+7*r.val) j.val) =
    if j.val = 0 then ((real Y).tier t).up.int (7*r.val)
    else if 20 ≤ j.val then ((real Y).tier t).up.int (7*r.val+(j.val-19)) else 0
  unfold Decode.embed
  by_cases z : j.val = 0
  · rw [ite_eq_left z,z]
    exact same _ (by omega)
  · have b : Nat.beq j.val 0 = false :=
      Bool.eq_false_iff.mpr fun c => z (Nat.eq_of_beq_eq_true c)
    rw [ite_eq_right z,b,Bool.cond_false]
    by_cases c : 20 ≤ j.val
    · have d : Nat.blt j.val 20 = false :=
        Bool.eq_false_iff.mpr fun e => absurd (Nat.blt_eq.mp e) (by omega)
      rw [d,Bool.cond_false,ite_eq_left c,← same _ (by omega)]
      exact congrArg (fun a => Decode.two 64 (Decode.mapU (real Y).files a)) (Nat.add_assoc _ _ _)
    · rw [(Nat.blt_eq.mpr (by omega) : Nat.blt j.val 20 = true),Bool.cond_true,ite_eq_right c]
      decide +kernel

/-- **`RowCells`:** what a row reads. -/
theorem row_cells : PriceSlots.RowCells (packet (real Y)) (cache (real Y)) t (real Y).φ
    ((real Y).tier t).up ((real Y).tier t).fold where
  words _ := rfl
  features i j := signed_phi (real Y) i j
  upward r j := upward_row t Y r j

/-! ## One direct matrix -/

/-- With the stated bank headers, comparing slices of the first word proves numerical agreement when
the parts of the second are the pieces of the first word. -/
theorem same_words {a b : Bank} {n c k : ℕ} (hc : 0 < c) (sa : a.stride = 128)
    (sb : b.stride = 128) (bias : a.bias = b.bias) (ta : a.total = n) (tb : b.total = n)
    (one : n ≤ a.per) (per : b.per = c) (count : (n-1)/c+1 = k)
    (ok : Word22.each (fun q => Nat.beq (CloseRule.cut (a.parts.get 0 a.depth 0) (128*c) q)
      (b.parts.get 0 b.depth q)) k = true) : a.int = b.int := by
  subst count
  funext i
  unfold Bank.int
  rw [ta,tb]
  by_cases h : i < n
  · have p : a.part i = a.parts.get 0 a.depth 0 := by
      unfold Bank.part
      rw [Nat.div_eq_of_lt (show i < a.per by omega)]
    have q : b.part i = CloseRule.cut (a.parts.get 0 a.depth 0) (128*c) (i/c) := by
      unfold Bank.part
      rw [per]
      exact (Nat.eq_of_beq_eq_true (Word22.each_iff.mp ok (i/c)
        (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))).symm
    have e := cut_field (a.parts.get 0 a.depth 0) 128 c (i/c) (i%c) (Nat.mod_lt _ hc)
    rw [Nat.div_add_mod] at e
    rw [ite_eq_left h,ite_eq_left h,p,q,sa,sb,bias,per,
      Nat.mod_eq_of_lt (show i < a.per by omega)]
    unfold Packed.valueAt
    rw [e]
  · rw [ite_eq_right h,ite_eq_right h]

theorem coarse_words : Word22.each (fun q => Nat.beq
    (CloseRule.cut (PacketFields.coarseDirect.parts.get 0 PacketFields.coarseDirect.depth 0)
      (128*3840) q)
    (_root_.Tables.coarseLanes.parts.get 0 _root_.Tables.coarseLanes.depth q)) 2 = true := by
  decide +kernel

theorem fine_words : Word22.each (fun q => Nat.beq
    (CloseRule.cut (PacketFields.fineDirect.parts.get 0 PacketFields.fineDirect.depth 0)
      (128*4000) q)
    (_root_.Tables.fineLanes.parts.get 0 _root_.Tables.fineLanes.depth q)) 7 = true := by
  decide +kernel

theorem coarse_same : PacketFields.coarseDirect.int = _root_.Tables.coarseLanes.int :=
  same_words (n := 7360) (c := 3840) (by decide) rfl rfl (by decide +kernel) rfl rfl
    (by decide : 7360 ≤ 65536) rfl (by decide) coarse_words

theorem fine_same : PacketFields.fineDirect.int = _root_.Tables.fineLanes.int :=
  same_words (n := 27840) (c := 4000) (by decide) rfl rfl (by decide +kernel) rfl rfl
    (by decide : 27840 ≤ 65536) rfl (by decide) fine_words

/-- The rule of a site reads the direct matrix only through its numbers. -/
theorem direct_same {φ a b c F : Bank} {k m i : ℕ} (e : a.int = b.int) :
    SiteRule φ a c F k m i = SiteRule φ b c F k m i := by
  have d : TableCodec.dotAt φ a = TableCodec.dotAt φ b := by
    funext k x r l
    unfold TableCodec.dotAt
    rw [e]
  unfold SiteRule PriceRange.Rule
  rw [d]

end

end RealTables
