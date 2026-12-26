module

public import Growth1324.Lower.Finite.Sites.SharedNetwork
public import Growth1324.Lower.Analytic.Slope.Test.FiniteTest

/-! # One integer table, one frozen law

Rates and envelopes are integers over 10^16. A site changes only the two residual tables,
so every site has literally the same rate columns as the law used by the analytic half. -/
@[expose] public section
namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Trajectory

def unit16 : ℤ := 10^16
def baseN : ℤ := 13962428658110000

/-- Shared by all sites. Only depths 0 to 4 are read. -/
structure RateTable where
  rate : Ticks
  upper : Forest → ℕ → ℤ
  cap : Forest → ℕ → ℤ

/-- Allowed to change with the site. -/
structure FloorTable where
  slack : Bool → Forest → ℕ → ℤ
  lower : Forest → ℕ → ℤ

abbrev RateLaw (m : Menu) (R : RateTable) : Prop :=
  (∀ f ∈ m.labels, ∀ d ∈ range 5,
    (∀ b : Bool, baseN ≤ R.rate b f d ∧ R.rate b f d ≤ R.upper f d ∧ R.rate b f d ≤ R.cap f d) ∧
    R.upper f d ≤ R.upper (promote f) d ∧ R.cap f d ≤ R.cap (promote f) d) ∧
  (∀ d ∈ range 5, ∀ b : Bool, R.rate b .nil d = baseN) ∧
  (∀ j ∈ range 5, ∀ i ∈ range 5, 0 < i → i ≤ j → R.cap .nil j ≤ R.cap .nil i)

abbrev FloorLaw (m : Menu) (S : FloorTable) : Prop :=
  ∀ f ∈ m.labels, ∀ d ∈ range 5,
    (∀ b : Bool, S.lower f d ≤ S.slack b f d) ∧ S.lower (promote f) d ≤ S.lower f d

noncomputable section

def tick (n : ℤ) : ℝ := (n:ℝ)/10^16

theorem tick_mono : Monotone tick := fun _ _ h ↦
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem tick_zero : tick 0 = 0 := by norm_num [tick]
theorem tick_one : tick unit16 = 1 := by norm_num [tick,unit16]
theorem tick_base : tick baseN = base8 := by norm_num [tick,baseN,base8]

theorem tick_nn {n : ℤ} (h : 0 ≤ n) : 0 ≤ tick n :=
  div_nonneg (by exact_mod_cast h) (by norm_num)

theorem tick_pos {n : ℤ} (h : 0 < n) : 0 < tick n :=
  div_pos (by exact_mod_cast h) (by norm_num)

theorem tick_lt {a b : ℤ} (h : a < b) : tick a < tick b := by
  have e : (a:ℝ) < b := by exact_mod_cast h
  exact div_lt_div_of_pos_right e (by norm_num)

theorem tick_add (a b : ℤ) : tick (a+b) = tick a + tick b := by
  unfold tick
  push_cast
  ring

theorem tick_if (p : Prop) [Decidable p] (a : ℤ) :
    tick (if p then a else 0) = if p then tick a else 0 := by
  split
  · rfl
  exact tick_zero

/-- Columns beyond depth four are the base by definition, not by a table entry. -/
def entry (n : ℕ → ℤ) (d : ℕ) : ℝ := if d ≤ 4 then tick (n d) else base8

theorem entry_low {n : ℕ → ℤ} {d : ℕ} (h : d ≤ 4) : entry n d = tick (n d) := ite_eq_left h
theorem entry_high {n : ℕ → ℤ} {d : ℕ} (h : 4 < d) : entry n d = base8 :=
  ite_eq_right (not_le.mpr h)

variable {m : Menu}

private theorem column {d : ℕ} (h : d ≤ 4) : d ∈ range 5 := mem_range.mpr (Nat.lt_succ_of_le h)

def frozenOf (R : RateTable) (S : FloorTable) (hr : RateLaw m R) (hs : FloorLaw m S) :
    Frozen m where
  rate b f := entry (R.rate b f)
  slack b f d := tick (S.slack b f d)
  upper f d := tick (R.upper f d)
  lower f d := tick (S.lower f d)
  cap f d := tick (R.cap f d)
  base := base8
  positive := by norm_num [base8]
  above b f hf d := by
    by_cases h : d ≤ 4
    · rw [entry_low h,← tick_base]
      exact tick_mono ((hr.1 f hf d (column h)).1 b).1
    rw [entry_high (not_le.mp h)]
  virtual b d := by
    by_cases h : d ≤ 4
    · rw [entry_low h,hr.2.1 d (column h) b,tick_base]
    exact entry_high (not_le.mp h)
  tail _ _ _ _ h := entry_high h
  bounded b f hf d h := by
    rw [entry_low h]
    obtain ⟨_,u,c⟩ := (hr.1 f hf d (column h)).1 b
    exact ⟨tick_mono u,tick_mono c,tick_mono ((hs f hf d (column h)).1 b)⟩
  promotion f hf d h := by
    obtain ⟨_,u,c⟩ := hr.1 f hf d (column h)
    exact ⟨tick_mono u,tick_mono c,tick_mono (hs f hf d (column h)).2⟩
  falling i j hi le hj := tick_mono (hr.2.2 j (mem_range.mpr (Nat.lt_succ_of_le hj)) i
    (mem_range.mpr (Nat.lt_succ_of_le (le.trans hj))) hi le)

variable {R : RateTable} {S S' : FloorTable} {hr : RateLaw m R}
  {hs : FloorLaw m S} {hs' : FloorLaw m S'}

theorem rate_low {d : ℕ} (h : d ≤ 4) (b : Bool) (f : Forest) :
    (frozenOf R S hr hs).rate b f d = tick (R.rate b f d) := entry_low h

/-- Definitional. No cell of the common table is compared twice. -/
theorem sameRates : SameRates (frozenOf R S hr hs) (frozenOf R S' hr hs') :=
  fun _ _ _ _ _ ↦ rfl

theorem bindsOf : Binds (frozenOf R S hr hs) R.rate where
  base := rfl
  table _ _ _ _ hd := entry_low (Nat.lt_succ_iff.mp (mem_range.mp hd))

/-- What the emitter supplies for the common law. -/
structure LawPacket (m : Menu) where
  rates : RateTable
  floors : FloorTable
  rate_ok : RateLaw m rates
  floor_ok : FloorLaw m floors

namespace LawPacket
variable (P : LawPacket m)

/-- The ONE law. Both the network bound and the crossing must be applied to this term. -/
def law : Frozen m := frozenOf P.rates P.floors P.rate_ok P.floor_ok

def site (S : FloorTable) (h : FloorLaw m S) : Frozen m := frozenOf P.rates S P.rate_ok h

theorem site_common (h : FloorLaw m S) : SameRates (P.site S h) P.law := sameRates
theorem binds : Binds P.law P.rates.rate := bindsOf

/-- `readyTicks` is a separate finite test. It does not follow from `RateLaw`. -/
theorem guard (h : readyTicks m P.rates.rate = true) {d : ℕ} {u : Forest}
    (hd : d ∈ range 5) (hu : u ∈ m.labels.erase .nil) : rowGuard P.rates.rate d u = true := by
  simp only [readyTicks,decide_eq_true_eq] at h
  exact h d hd u hu

/-- A third test, not contained in `readyTicks`: exact leaf at depth zero against the base. -/
def LeafReady : Prop := ratioGuard (P.rates.rate false Eight.leaf 0) baseN = true

end LawPacket
end
end Domino.Motif.Bind
