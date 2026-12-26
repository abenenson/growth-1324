module

public import Growth1324.Lower.Law.RateLaw
public import Growth1324.Lower.Law.MarkedRenewal

/-! # First-child rates and residuals

The state stores the last nonempty sibling forest and the number of
consecutive empty gaps since that trigger. The initial run has no trigger.
-/
@[expose] public section
namespace Domino.Motif
open Forest
noncomputable section

structure Record where
  trigger : Forest
  depth : ℕ

def Record.advance (s : Record) : Record := ⟨s.trigger,s.depth+1⟩
def Record.next (s : Record) (g : Forest) : Record :=
  if g = .nil then s.advance else ⟨g,0⟩

variable {m : Menu} {t : Frozen m}

/-- The four empty payments and the fixed point test for one site. -/
structure Chain (t : Frozen m) where
  a : ℝ
  b : ℝ
  nonneg : 0 ≤ b
  strict : b < t.base
  z : ℕ → ℝ
  positive : ∀ d, 0 ≤ z d
  mono : Monotone z
  limit : ∀ d ≥ 4, z d = z 4
  start : z 4 ≤ 1
  fixed : z 4 ≤ (a-t.base)/(t.base-b)
  frozen : ∀ d, 1 ≤ d → d ≤ 4 → z d ≤ t.lower .nil d
  safe : ∀ mode f, f ∈ m.labels → f ≠ .nil → ∀ d ≤ 4, 0 ≤ t.slack mode f d
  payments : ∀ mode f, f ∈ m.labels → f ≠ .nil → ∀ d < 4,
    (1+t.slack mode f (d+1))*t.rate mode f (d+1) ≤ a + b*t.slack mode f d

namespace Chain
variable (c : Chain t)

def floor (s : Record) :=
  if s.trigger ≠ .nil ∧ s.depth ≤ 4 then t.certified s.trigger s.depth else c.z 4

theorem nn (s : Record) : 0 ≤ c.floor s := by
  unfold floor
  split
  · rename_i h
    exact c.safe _ _ (m.label_spec s.trigger).1 (m.label_ne h.1) _ h.2
  · exact c.positive _

theorem z_le (i : ℕ) : c.z i ≤ c.z 4 := by
  rcases le_total i 4 with h|h
  · exact c.mono h
  · exact (c.limit i h).le

/-- A run of at least i empty gaps. The first vertex of the whole
forest is included in the count of its initial run. -/
theorem universal (s : Record) {i : ℕ} (hi : 1 ≤ i) (h : i ≤ s.depth) :
    c.z i ≤ c.floor s := by
  unfold floor
  split
  · rename_i hs
    exact (c.mono h).trans ((c.frozen _ (hi.trans h) hs.2).trans
      (t.context (f := s.trigger) (Promotes.empty _) hs.2).2.2)
  · exact c.z_le i

/-- The first retained root in mode one might have a nonempty context. -/
theorem first (s : Record) (hidden : Bool) (known : hidden = false → 1 ≤ s.depth)
    (valid : s.depth = 0 → s.trigger ≠ .nil) :
    (if hidden then min (c.z 1) (t.lower .nil 0) else c.z 1) ≤ c.floor s := by
  cases hidden
  · exact c.universal s le_rfl (known rfl)
  by_cases he : s.depth = 0
  · rw [floor,ite_eq_left (show s.trigger ≠ .nil ∧ s.depth ≤ 4 from
      ⟨valid he,by omega⟩),he]
    exact (min_le_right _ _).trans (t.context (f := s.trigger) (Promotes.empty _)
      (by decide : 0 ≤ 4)).2.2
  · exact (min_le_left _ _).trans (c.universal s le_rfl (by omega))

theorem baseline (s : Record) (h : s.trigger = .nil ∨ 4 ≤ s.depth) :
    t.actual s.trigger (s.depth+1) = t.base ∧ c.floor s.advance = c.z 4 ∧
      c.z 4 ≤ c.floor s := by
  rcases h with he|he
  · have g := (t.known m.empty).1
    simp [Record.advance,floor,he,g,t.virtual]
  refine ⟨t.tail _ _ (m.label_spec _).1 _ (by omega : 4 < s.depth+1),?_,
    c.universal s (by decide) he⟩
  exact ite_eq_right (by simp [Record.advance]; omega)

/-- One affine comparison handles long runs, initial runs, and the
four certified continuation payments. -/
theorem step (s : Record) :
    (1+c.floor s.advance) * t.actual s.trigger (s.depth+1) ≤ c.a+c.b*c.floor s := by
  by_cases h : s.trigger = .nil ∨ 4 ≤ s.depth
  · obtain ⟨he,hh,hf⟩ := c.baseline s h
    have a := (le_div_iff₀ (sub_pos.mpr c.strict)).mp c.fixed
    rw [he,hh]
    linarith only [a,mul_le_mul_of_nonneg_left hf c.nonneg]
  push Not at h
  have hi : s.depth+1 ≤ 4 := h.2
  simp only [floor,Record.advance,ne_eq,h.1,not_false_eq_true,hi,h.2.le,and_self,ite_true]
  exact c.payments _ _ (m.label_spec _).1 (m.label_ne h.1) _ h.2
/-- At an empty gap, the one-step bounds and the previous residual bound propagate the floor to the next record. -/
theorem empty_payment (d : Predictor.Driver) {i : ℕ} (s : Record)
    (skip : ∀ k < i, d.Q k (i+1) = 0 ∧ d.bill k (i+1) = 0)
    (ha : c.a ≤ d.combined i (i+1)) (hb : c.b ≤ d.Q i (i+1))
    (hr : d.r (i+1) = t.actual s.trigger (s.depth+1)) (prev : c.floor s ≤ d.h i) :
    c.floor s.advance ≤ d.h (i+1) :=
  d.empty_update skip ha c.nonneg hb (c.nn s) prev (by rw [hr]; exact c.step s)

end Chain
end
end Domino.Motif
