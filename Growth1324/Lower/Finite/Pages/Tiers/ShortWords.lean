module

public import Growth1324.Lower.Finite.Pages.Tiers.CrossProducts
public import Growth1324.Lower.Finite.Pages.Tiers.RowSubtraction

/-! # Bulk tier: short upper words, shifts only

The score is moved upward to a binary grid by one multiplication and one
shift and an increment. Indexing uses bit fields. The final word also adds one after shifting.
`Short` has no fixed entry widths. `Cost.shortBank` uses 135 and 49 bits. The
product inside `raw` is computed with natural-number multiplication before the final
shift and increment in `word`.
-/
@[expose] public section
namespace Domino.Tier
open Set

/-- The ceiling of `2^104 / tick`. -/
def rise : ℕ := 2028240960365168

theorem rise_ok : 2^104 ≤ rise*tick := by norm_num [rise, tick]

/-- Upward image of `s/tick` in units of `2^-40`. -/
def phase (s : ℕ) : ℕ := Nat.shiftRight (s*rise) 64 + 1

/-- `96 * 2^160` times the quartic bound at `m/2^40`. The four constants are
`16*2^40`, `48*2^80`, `96*2^120` and `96*2^160`. They are literals so that no
power is evaluated per lane, and `quart_eq` checks them. -/
def quart (m : ℕ) : ℕ :=
  (((5*m + 17592186044416)*m + 58028439341502200385896448)*m +
    127605887595351923798765477786913079296)*m +
      140304157183766680147553743940763169886969524125696

theorem quart_eq (m : ℕ) :
    quart m = (((5*m + 16*2^40)*m + 48*2^80)*m + 96*2^120)*m + 96*2^160 := by
  norm_num [quart]

def raw (t : Short) (b s : ℕ) : ℕ :=
  once (phase s) fun p ↦ once (Nat.land p 4294967295) fun m ↦
    b * (t.coarse (Nat.shiftRight p 40) *
      t.fine (Nat.land (Nat.shiftRight p 32) 255)) * quart m

def word (t : Short) (e b s : ℕ) : ℕ := Nat.shiftRight (raw t b s) e + 1

def Short.bits (t : Short) := t.cs + t.fs + 160

theorem land_mask (x k : ℕ) : Nat.land x (2^k-1) = x % 2^k :=
  Nat.and_two_pow_sub_one_eq_mod x k

theorem phase_split (p : ℕ) :
    p = 1099511627776*(p/1099511627776) + 4294967296*(p/4294967296%256) + p%4294967296 := by
  omega

theorem phase_index {s : ℕ} (hs : s ≤ 64*tick) : phase s / 1099511627776 ≤ 64 := by
  have e : phase s = s*rise/18446744073709551616 + 1 := by
    rw [phase]
    change (s*rise) >>> 64 + 1 = _
    rw [Nat.shiftRight_eq_div_pow]
  rw [e]
  unfold tick rise at *
  omega

section Real
noncomputable section

theorem phase_sound (s : ℕ) : (s:ℝ)/tick ≤ (phase s:ℝ)/2^40 := by
  have a : s*rise < (phase s)*2^64 := by
    have h : phase s = s*rise/2^64 + 1 := by
      rw [phase]
      change (s*rise) >>> 64 + 1 = _
      rw [Nat.shiftRight_eq_div_pow]
    rw [h, Nat.add_mul, one_mul]
    exact Nat.lt_div_mul_add (Nat.two_pow_pos 64)
  have b : (2:ℝ)^104 ≤ rise*tick := by exact_mod_cast rise_ok
  have c : (s:ℝ)*rise ≤ phase s*2^64 := by exact_mod_cast a.le
  have hD := tick_pos
  rw [div_le_div_iff₀ hD (by positivity)]
  have hr : (0:ℝ) < rise := by norm_num [rise]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^64)
  calc
    (s:ℝ)*2^40*2^64 = (s:ℝ)*2^104 := by ring
    _ ≤ (s:ℝ)*((rise:ℝ)*(tick:ℝ)) := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)
    _ = (s:ℝ)*(rise:ℝ)*(tick:ℝ) := by ring
    _ ≤ (phase s:ℝ)*2^64*(tick:ℝ) := mul_le_mul_of_nonneg_right c hD.le
    _ = (phase s:ℝ)*(tick:ℝ)*2^64 := by ring

theorem quart_sound {m : ℕ} (hm : m < 2^32) :
    96*2^160 * Real.exp ((m:ℝ)/2^40) ≤ quart m := by
  have hc : (m:ℝ) ≤ 2^40 := by
    have : m ≤ 2^40 := hm.le.trans (by norm_num)
    exact_mod_cast this
  obtain ⟨u,hu,ue⟩ : ∃ u ∈ Icc (0:ℝ) 1, (m:ℝ)/2^40 = u :=
    ⟨_,⟨by positivity,(div_le_one (by positivity)).mpr hc⟩,rfl⟩
  have mu : (m:ℝ) = u*2^40 := by
    rw [← ue, div_mul_cancel₀ _ (by positivity : (2:ℝ)^40 ≠ 0)]
  rw [ue]
  calc
    96*2^160 * Real.exp u = 2^160 * (96*Real.exp u) := by ring
    _ ≤ 2^160 * (96 + 96*u + 48*u^2 + 16*u^3 + 5*u^4) :=
      mul_le_mul_of_nonneg_left (quartic hu) (by positivity)
    _ = _ := by rw [quart_eq]; push_cast; rw [mu]; ring

private theorem raw_core {t : Short} (ht : t.Above) {b s p a c m : ℕ} (ha : a ≤ 64)
    (hb : c < 256) (hm : m < 2^32) (eq : p = 1099511627776*a + 4294967296*c + m)
    (up : (s:ℝ)/tick ≤ (p:ℝ)/2^40) :
    (2:ℝ)^t.bits * (b * Real.exp ((s:ℝ)/tick - 32)) ≤
      ((b * (t.coarse a * t.fine c) * quart m : ℕ):ℝ) := by
  have A := ht.coarse a ha
  have F := ht.fine c hb
  have M := quart_sound hm
  have x : (s:ℝ)/tick - 32 ≤ ((a:ℝ)-32) + (c:ℝ)/256 + (m:ℝ)/2^40 := by
    have pe : (p:ℝ)/2^40 = a + (c:ℝ)/256 + (m:ℝ)/2^40 := by
      rw [eq]
      push_cast
      ring
    linarith
  have ex : Real.exp ((s:ℝ)/tick - 32) ≤
      Real.exp ((a:ℝ)-32) * Real.exp ((c:ℝ)/256) * Real.exp ((m:ℝ)/2^40) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr x
  have AF : (2:ℝ)^t.cs * Real.exp ((a:ℝ)-32) * (2^t.fs * Real.exp ((c:ℝ)/256)) ≤
      t.coarse a * (96 * t.fine c) := mul_le_mul A F (by positivity) (Nat.cast_nonneg _)
  have all := mul_le_mul AF M (by positivity) (by positivity)
  push_cast
  calc
    (2:ℝ)^t.bits * (b * Real.exp ((s:ℝ)/tick - 32)) ≤
        2^t.bits * (b * (Real.exp ((a:ℝ)-32) * Real.exp ((c:ℝ)/256) * Real.exp ((m:ℝ)/2^40))) := by
      gcongr
    _ = b/96 * ((2:ℝ)^t.cs * Real.exp ((a:ℝ)-32) * (2^t.fs * Real.exp ((c:ℝ)/256)) *
          (96*2^160 * Real.exp ((m:ℝ)/2^40))) := by
      rw [Short.bits, pow_add, pow_add]; ring
    _ ≤ b/96 * (t.coarse a * (96 * t.fine c) * quart m) :=
      mul_le_mul_of_nonneg_left all (by positivity)
    _ = _ := by ring

/-- The unrounded bulk product dominates the scaled demand of one mark. -/
theorem raw_sound {t : Short} (ht : t.Above) {b s : ℕ} (hs : s ≤ 64*tick) :
    (2:ℝ)^t.bits * (b * Real.exp ((s:ℝ)/tick - 32)) ≤ raw t b s := by
  have hb : phase s / 4294967296 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hm : phase s % 4294967296 < 2^32 := Nat.mod_lt _ (by norm_num)
  have form : raw t b s = b * (t.coarse (phase s / 1099511627776) *
      t.fine (phase s / 4294967296 % 256)) * quart (phase s % 4294967296) := by
    have i : Nat.shiftRight (phase s) 40 = phase s / 1099511627776 := by
      change phase s >>> 40 = _
      rw [Nat.shiftRight_eq_div_pow]
    have j : Nat.land (Nat.shiftRight (phase s) 32) 255 = phase s / 4294967296 % 256 := by
      change Nat.land (phase s >>> 32) (2^8-1) = _
      rw [land_mask, Nat.shiftRight_eq_div_pow]
      norm_num
    have l : Nat.land (phase s) 4294967295 = phase s % 4294967296 := land_mask _ 32
    rw [raw, once_eq, once_eq, i, j, l]
  rw [form]
  exact raw_core ht (phase_index hs) hb hm (phase_split _) (phase_sound s)

theorem word_sound {t : Short} (ht : t.Above) {e b s : ℕ} (hs : s ≤ 64*tick) :
    (2:ℝ)^t.bits * (b * Real.exp ((s:ℝ)/tick - 32)) ≤ word t e b s * 2^e := by
  refine (raw_sound ht hs).trans ?_
  have h : raw t b s ≤ word t e b s * 2^e := by
    rw [word]
    change _ ≤ (raw t b s >>> e + 1) * 2^e
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul, one_mul]
    exact (Nat.lt_div_mul_add (Nat.two_pow_pos e)).le
  exact_mod_cast h

end
end Real

/-! ## One column of comparisons -/

/-- Supplies and debits are packed once and scaled once. Only `word` is
evaluated for each lane. The rate `c` belongs to the column. -/
structure Column where
  k : ℕ
  n : ℕ
  /-- Fraction bits kept in a lane word. -/
  f : ℕ
  /-- Discarded bits. -/
  e : ℕ
  c : ℕ
  credit : ℕ → ℕ
  debit : ℕ → ℕ
  budget : ℕ → ℕ
  score : ℕ → ℕ

namespace Column
variable (x : Column)

/-- Packed words offered by the producer, each tied to its lanes by one equality. -/
structure Pages where
  credit : ℕ
  debit : ℕ

structure Pages.Valid (g : Pages) : Prop where
  credit : g.credit = pack (x.k+1) x.credit x.n
  debit : g.debit = pack (x.k+1) x.debit x.n

structure Fits (t : Short) : Prop where
  bits : x.f + x.e = t.bits
  range : ∀ i < x.n, x.score i ≤ 64*tick
  supply : ∀ i < x.n, 2^x.f * x.credit i < 2^x.k
  cost : ∀ i < x.n, 2^x.f * x.debit i + x.c * word t x.e (x.budget i) (x.score i) ≤ 2^x.k

def words (t : Short) := pack (x.k+1) (fun i ↦ word t x.e (x.budget i) (x.score i)) x.n

/-- One comparison for the row. No page equality is evaluated here. -/
def bulk (t : Short) (g : Pages) (miss : List ℕ) : Bool :=
  rowTest x.k x.n (2^x.f * g.credit) (2^x.f * g.debit + x.c * x.words t) miss

/-- The real price inequality for lane `i`. -/
def Priced (i : ℕ) : Prop :=
  (x.c:ℝ) * x.budget i * Real.exp ((x.score i:ℝ)/tick - 32) + x.debit i ≤ x.credit i

theorem bulk_sound {t : Short} (ht : t.Above) {g : Pages} (hg : Pages.Valid x g)
    (fit : x.Fits t) {miss : List ℕ} (ok : x.bulk t g miss = true) {i : ℕ} (hi : i < x.n) :
    x.Priced i ∨ i ∈ miss := by
  rw [bulk, hg.credit, hg.debit, words, pack_mul, pack_mul, pack_mul, pack_add] at ok
  refine (row_sound fit.supply fit.cost ok hi).imp_left fun h ↦ ?_
  have w := word_sound ht (e := x.e) (b := x.budget i) (fit.range i hi)
  have r : (2:ℝ)^x.f * x.debit i + x.c * word t x.e (x.budget i) (x.score i) ≤
      2^x.f * x.credit i := by exact_mod_cast h
  have b : (2:ℝ)^t.bits = 2^x.f * 2^x.e := by rw [← fit.bits, pow_add]
  have pe : (0:ℝ) < 2^x.e := by positivity
  unfold Priced
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^t.bits)
  calc
    (2:ℝ)^t.bits * (x.c * x.budget i * Real.exp ((x.score i:ℝ)/tick - 32) + x.debit i) =
        x.c * (2^t.bits * (x.budget i * Real.exp ((x.score i:ℝ)/tick - 32))) +
          2^t.bits * x.debit i := by ring
    _ ≤ x.c * (word t x.e (x.budget i) (x.score i) * 2^x.e) + 2^t.bits * x.debit i :=
      add_le_add (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)) le_rfl
    _ = (2^x.f * x.debit i + x.c * word t x.e (x.budget i) (x.score i)) * 2^x.e := by
      rw [b]; ring
    _ ≤ 2^x.f * x.credit i * 2^x.e := mul_le_mul_of_nonneg_right r pe.le
    _ = _ := by rw [b]; ring

/-- The signed path for one listed lane. A debit above the credit is rejected
before subtraction, so the natural subtraction never saturates. -/
def narrow (w : Wide) (i : ℕ) : Bool :=
  once (x.credit i) fun p ↦ once (x.debit i) fun q ↦
    Nat.ble q p && precise w (p-q) (x.c * x.budget i) (x.score i)

theorem narrow_sound {w : Wide} (hw : w.Above) {i : ℕ} (ok : x.narrow w i = true) :
    x.Priced i := by
  simp only [narrow, once_eq, Bool.and_eq_true] at ok
  have h := precise_sound hw ok.2
  push_cast [Nat.cast_sub (Nat.le_of_ble_eq_true ok.1)] at h
  unfold Priced
  linarith

/-- Bulk test for the row, then the listed lanes. `last` is any further sound reader. -/
def accept (t : Short) (w : Wide) (g : Pages) (miss : List ℕ) (last : ℕ → Bool) : Bool :=
  x.bulk t g miss && miss.all fun i ↦ x.narrow w i || last i

theorem accept_sound {t : Short} {w : Wide} (ht : t.Above) (hw : w.Above) {g : Pages}
    (hg : Pages.Valid x g) (fit : x.Fits t) {miss : List ℕ} {last : ℕ → Bool}
    (hl : ∀ i ∈ miss, last i = true → x.Priced i)
    (ok : x.accept t w g miss last = true) {i : ℕ} (hi : i < x.n) : x.Priced i := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  rcases x.bulk_sound ht hg fit a hi with h|h
  · exact h
  · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp b i h) with p|p
    · exact x.narrow_sound hw p
    · exact hl i h p

end Column
end Domino.Tier
