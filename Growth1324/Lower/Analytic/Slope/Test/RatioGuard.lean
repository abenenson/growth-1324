module

public import Growth1324.Lower.Law.Rates

/-! # The ratio guard from two root caps

`readyTicks` tests two rate ratios for every listed label at five depths. Caps rise along
promotion and every promotion chain ends at the empty label, so the root caps bound every rate.
Two integer comparisons then give `readyTicks` and the separate leaf guard `LeafReady`.

The condition is sufficient, not necessary. The caps are read from the table of the packet, and no
rate table is supplied here. -/
@[expose] public section
namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Trajectory

theorem baseN_pos : 0 < baseN := by norm_num [baseN]

/-- For positive `B`, two integers between `B` and `5B/3` pass the guard in either order. -/
theorem ratio_of_band {B a b : ℤ} (pos : 0 < B) (la : B ≤ a) (ua : 3*a ≤ 5*B)
    (lb : B ≤ b) (ub : 3*b ≤ 5*B) : ratioGuard a b = true := by
  simp only [ratioGuard,decide_eq_true_eq]
  refine ⟨pos.trans_le la,pos.trans_le lb,?_⟩
  rcases le_total b a with s|s
  · rw [abs_of_nonneg (sub_nonneg.mpr s)]
    omega
  rw [abs_of_nonpos (sub_nonpos.mpr s)]
  omega

variable {m : Menu} {R : RateTable}

/-- The caps rise along promotion, and promotion ends at the empty label. -/
theorem cap_le_nil (h : RateLaw m R) {u : Forest} (hu : u ∈ m.labels) {d : ℕ}
    (hd : d ∈ range 5) : R.cap u d ≤ R.cap .nil d := by
  have climb (g : Forest) (p : Promotes u g) : g ∈ m.labels ∧ R.cap u d ≤ R.cap g d := by
    induction p with
    | refl => exact ⟨hu,le_rfl⟩
    | @step g _ ih => exact ⟨m.closed g ih.1,ih.2.trans (h.1 g ih.1 d hd).2.2⟩
  exact (climb .nil (Promotes.empty u)).2

/-- So no root cap can lie below a listed rate of its depth, in either mode. -/
theorem rate_le_root (h : RateLaw m R) (b : Bool) {u : Forest} (hu : u ∈ m.labels) {d : ℕ}
    (hd : d ∈ range 5) : R.rate b u d ≤ R.cap .nil d :=
  ((h.1 u hu d hd).1 b).2.2.trans (cap_le_nil h hu hd)

/-- Both comparisons are needed. The law orders the root caps from depth one on, so depth zero
is not covered by depth one. -/
abbrev Banded (R : RateTable) : Prop :=
  3*R.cap .nil 0 ≤ 5*baseN ∧ 3*R.cap .nil 1 ≤ 5*baseN

/-- The largest root cap that `Banded` accepts, in units of 1e-16. -/
def capLimit : ℤ := 23270714430183333

theorem banded_iff : Banded R ↔ R.cap .nil 0 ≤ capLimit ∧ R.cap .nil 1 ≤ capLimit := by
  simp only [Banded,baseN,capLimit]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> omega

theorem root_band (h : RateLaw m R) (w : Banded R) {d : ℕ} (hd : d ∈ range 5) :
    3*R.cap .nil d ≤ 5*baseN := by
  rcases Nat.eq_zero_or_pos d with rfl|p
  · exact w.1
  have e : R.cap .nil d ≤ R.cap .nil 1 :=
    h.2.2 d hd 1 (mem_range.mpr (by decide)) Nat.one_pos (Nat.succ_le_of_lt p)
  have v : 3*R.cap .nil 1 ≤ 5*baseN := w.2
  omega

/-- Under `RateLaw` and `Banded`, each listed rate in either mode at depths 0 to 4 lies between the base and five thirds of it. -/
theorem rate_band (h : RateLaw m R) (w : Banded R) (b : Bool) {u : Forest}
    (hu : u ∈ m.labels) {d : ℕ} (hd : d ∈ range 5) :
    baseN ≤ R.rate b u d ∧ 3*R.rate b u d ≤ 5*baseN := by
  have lo := ((h.1 u hu d hd).1 b).1
  have up := rate_le_root h b hu hd
  have r := root_band h w hd
  exact ⟨lo,by omega⟩

/-- The guard from the rates alone. Use it when the caps are too loose for `Banded`. -/
theorem ready_of_rates (h : ∀ (b : Bool), ∀ u ∈ m.labels, ∀ d ∈ range 5,
    baseN ≤ R.rate b u d ∧ 3*R.rate b u d ≤ 5*baseN) : readyTicks m R.rate = true := by
  simp only [readyTicks,decide_eq_true_eq]
  intro d hd u hu
  have k := (mem_erase.mp hu).2
  obtain ⟨la,ua⟩ := h true u k d hd
  obtain ⟨lb,ub⟩ := h true (promote u) (m.closed u k) d hd
  obtain ⟨lc,uc⟩ := h false u k d hd
  exact Bool.and_eq_true_iff.mpr
    ⟨ratio_of_band baseN_pos la ua lb ub,ratio_of_band baseN_pos lc uc la ua⟩

namespace LawPacket
variable (P : LawPacket m)

/-- The field `ready` of `SeenHalf` and `LineHalf`. -/
theorem ready_band (w : Banded P.rates) : readyTicks m P.rates.rate = true :=
  ready_of_rates fun b _ hu _ hd ↦ rate_band P.rate_ok w b hu hd

/-- The leaf guard that the head needs. `readyTicks` does not imply it. -/
theorem leaf_band (w : Banded P.rates) : P.LeafReady := by
  have k := rate_band P.rate_ok w false m.singleton (d := 0) (mem_range.mpr (by decide))
  have g : ratioGuard (P.rates.rate false Eight.leaf 0) baseN = true :=
    ratio_of_band baseN_pos k.1 k.2 le_rfl (by norm_num [baseN])
  exact g

end LawPacket
end Domino.Motif.Bind
