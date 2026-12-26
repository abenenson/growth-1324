module

public import Growth1324.Lower.Finite.Bills.StoredRows

/-! # Cheap reads of one site, on the same words

A test of a page reads whole words. A walk reads one site, and `Form.read` is dear there. The forms below give the
same numbers from the same words.

* `lower` and `upper` cut one lane out by a shift and a mask. `read_lower` and `read_upper` say that they are
  `Form.read`, and `lower_digit` that the first is the number in the lane.
* `Bank.find` is `Bank.get` by a direct recursor.
* `Bank.column` collects the lower bills of one site in one pass, 64 bits each, without a search. A walk binds a
  page once and then reads from it: `column_read`. The test `fits` says that each lower bill has 64 bits. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.SiteWords
open PackedSite
noncomputable section

/-! ## One lane -/

/-- The lower bill or the discount of a site. -/
def lower (a z : ℕ) : ℕ := Nat.land (Nat.shiftRight z (Nat.mul 192 a)) (2^104-1)

/-- The upper bill of a site. -/
def upper (a z : ℕ) : ℕ :=
  Nat.add (lower a z) (Nat.land (Nat.shiftRight z (Nat.add (Nat.mul 192 a) 104)) (2^52-1))

theorem lower_digit (a z : ℕ) : lower a z = digit z a % 2^104 := by
  change (z >>> (192*a)) &&& (2^104-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,digit,radix,← pow_mul,Nat.mod_mod_of_dvd]
  exact pow_dvd_pow 2 (by decide)

theorem upper_digit (a z : ℕ) : upper a z = digit z a % 2^104+digit z a / 2^104 % 2^52 := by
  rw [← lower_digit]
  refine congrArg (lower a z+·) ?_
  change (z >>> (192*a+104)) &&& (2^52-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,digit,radix,← pow_mul,pow_add,← Nat.div_div_eq_div_mul,
    show 2^192 = 2^104*2^88 by decide,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd]
  exact pow_dvd_pow 2 (by decide)

/-- **The same number as the form**, for every word. -/
theorem read_lower (a : Fin 80) (z : ℕ) : Form.read a (low z) = ((lower a.val z : ℕ) : ℤ) := by
  rw [read_low,lower_digit]

theorem read_upper (a : Fin 80) (z : ℕ) : Form.read a (high z) = ((upper a.val z : ℕ) : ℤ) := by
  rw [read_high,read_low,upper_digit,Nat.cast_add]

/-! ## One pass over a bank -/

namespace Bank

def find (t : Bank) : ℕ → Option ℕ :=
  Bank.rec (motive := fun _ ↦ ℕ → Option ℕ) (fun k w i ↦ bif Nat.beq i k then some w else none)
    (fun p _ _ l r i ↦ bif Nat.ble i p then l i else r i) t

theorem find_eq (t : Bank) (i : ℕ) : t.find i = t.get i := by
  induction t with
  | leaf k w => rfl
  | fork p l r hl hr =>
    change (bif Nat.ble i p then l.find i else r.find i) = (bif Nat.ble i p then l.get i else r.get i)
    rw [hl,hr]

/-- Combine the lower bills starting at `s` with 64-bit spacing. `column_law` requires the bank to pass `fits`. -/
def column (a : ℕ) (t : Bank) : ℕ → ℕ :=
  Bank.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ w _ ↦ lower a w)
    (fun p _ _ l r s ↦ Nat.add (l s) (Nat.shiftLeft (r (Nat.succ p)) (Nat.mul 64 (Nat.sub (Nat.succ p) s)))) t

end Bank

/-- No lower bill of the word has more than 64 bits. -/
def fits (z : ℕ) : Bool := Nat.beq (slice z 64 40) 0

theorem fits_lower {z a : ℕ} (h : fits z = true) (ha : a < 80) : lower a z < 2^64 := by
  have e := digit_slice (z := z) (s := 64) (m := 40) ha (by decide)
  rw [Nat.eq_of_beq_eq_true h,digit,Nat.zero_div,Nat.zero_mod] at e
  rw [lower_digit,show 2^104 = 2^64*2^40 by decide,Nat.mod_mul,← e,Nat.mul_zero,Nat.add_zero]
  exact Nat.mod_lt _ (Nat.two_pow_pos 64)

theorem column_law {t : Bank} {a s e : ℕ} (ha : a < 80) (h : t.holds fits s e = true) :
    t.column a s < 2^(64*(e-s)) ∧ ∀ i, s ≤ i → i < e → ∃ w, t.get i = some w ∧
      t.column a s / 2^(64*(i-s)) % 2^64 = lower a w := by
  induction t generalizing s e with
  | leaf k w =>
    simp only [Bank.holds,Bool.and_eq_true,Nat.beq_eq] at h
    obtain ⟨rfl,rfl,ok⟩ := h
    have lt := fits_lower ok ha
    change lower a w < _ ∧ _
    rw [Nat.add_sub_cancel_left,Nat.mul_one]
    refine ⟨lt,fun i lo hi ↦ ⟨w,?_,?_⟩⟩
    · obtain rfl : i = k := by omega
      simp [Bank.get]
    · obtain rfl : i = k := by omega
      change lower a w / _ % _ = _
      rw [Nat.sub_self,Nat.mul_zero,pow_zero,Nat.div_one,Nat.mod_eq_of_lt lt]
  | fork p l r hl hr =>
    rw [Bank.holds,Bool.and_eq_true] at h
    have x := Bank.holds_le h.1
    have y := Bank.holds_le h.2
    obtain ⟨u,ul⟩ := hl h.1
    obtain ⟨v,vr⟩ := hr h.2
    have e0 : (Bank.fork p l r).column a s = l.column a s+r.column a (p+1)*2^(64*(p+1-s)) := by
      change l.column a s+(r.column a (p+1)) <<< (64*(p+1-s)) = _
      rw [Nat.shiftLeft_eq]
    rw [e0]
    constructor
    · have w : 64*(e-s) = 64*(e-(p+1))+64*(p+1-s) := by omega
      rw [w,pow_add]
      calc _ < 2^(64*(p+1-s))+r.column a (p+1)*2^(64*(p+1-s)) := Nat.add_lt_add_right u _
        _ = (r.column a (p+1)+1)*2^(64*(p+1-s)) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ v
    intro i lo hi
    rw [Bank.get]
    by_cases c : i ≤ p
    · rw [Nat.ble_eq.mpr c,Bool.cond_true]
      obtain ⟨w,hw,q⟩ := ul i lo (by omega)
      refine ⟨w,hw,?_⟩
      have m : 64*(p+1-s) = 64*(p-i)+64+64*(i-s) := by omega
      rw [m,pow_add,← Nat.mul_assoc,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),pow_add,← Nat.mul_assoc,
        Nat.add_mul_mod_self_right,q]
    · rw [Bool.eq_false_iff.mpr fun z ↦ c (Nat.ble_eq.mp z),Bool.cond_false]
      obtain ⟨w,hw,q⟩ := vr i (by omega) hi
      refine ⟨w,hw,?_⟩
      have m : 64*(i-s) = 64*(p+1-s)+64*(i-(p+1)) := by omega
      rw [m,pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt u,Nat.zero_add,q]

/-- **A read from the column of a site is the read of the form.** The word is there. -/
theorem column_read {t : Bank} {s e i : ℕ} (a : Fin 80) (h : t.holds fits s e = true) (lo : s ≤ i) (hi : i < e) :
    ∃ w, t.get i = some w ∧ ((Nat.land (Nat.shiftRight (t.column a.val s) (64*(i-s))) (2^64-1) : ℕ) : ℤ) =
      Form.read a (low w) := by
  obtain ⟨w,hw,q⟩ := (column_law a.isLt h).2 i lo hi
  refine ⟨w,hw,?_⟩
  rw [read_lower,← q]
  change (((t.column a.val s >>> (64*(i-s))) &&& (2^64-1) : ℕ) : ℤ) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]

end
end Domino.Motif.Bind.SiteWords

namespace Domino.Motif.Bind.Assembly
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Copy Rule BillTest SiteWords
noncomputable section
variable {ps : List (Code × Mark)} {S lo hi n u v : ℕ} {F : Ticks.Frame} {cell : ℕ → Ticks.Cell}
  (law : F.Law ps) (h : Ticks.RangeLaw S lo hi F cell 0 n u v) {depth : ℕ} (deep : n ≤ 2^depth)

include law h deep in
/-- The bills that a reader of the site sees for the label of row `j`, in the cheap form. -/
theorem store_lower {D : SiteData ps.length} {bills fees : ℕ → Option ℕ} {z0 : ℕ} {a : Fin 80}
    (holds : Holds (Ticks.tableOf cell 0 n depth) ((lanesOf bills fees z0).site a) D)
    {j z : ℕ} (hj : j < n) (hz : bills j = some z) :
    D.bills.lo (cell j).label = ((lower a.val z : ℕ) : ℤ) ∧ D.bills.hi (cell j).label = ((upper a.val z : ℕ) : ℤ) := by
  obtain ⟨x,y⟩ := store_read law h deep holds hj hz
  exact ⟨x.trans (read_lower a z),y.trans (read_upper a z)⟩

end
end Domino.Motif.Bind.Assembly
