module

public import Growth1324.Lower.Analytic.Turn.Readout.ExactSlacks

/-! # Endpoint enclosures imply the vertical and reduced slope bounds -/
@[expose] public section
namespace Domino.Motif.Eight.EndpointDet
open Station Spatial
set_option maxHeartbeats 500000

variable {p : ℕ} {x : Point}

/-- Same-grid containment preserves the validity requirement on both cells. -/
def inside (a b : Compact.Cell p) : Bool :=
  valid a && valid b && decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)

def refines (a b : Spatial.Output p) : Bool :=
  inside a.fs b.fs && inside a.fz b.fz && inside a.gs b.gs && inside a.gz b.gz

theorem enlarge {a b : Compact.Cell p} {r : ℝ} (h : Bound a r)
    (i : inside a b = true) : Bound b r := by
  simp only [inside, valid, Bool.and_eq_true, decide_eq_true_eq] at i
  obtain ⟨⟨_, vb, _⟩, l, u⟩ := i
  have hl : (b.lo : ℝ) ≤ a.lo := by exact_mod_cast l
  have hu : (a.hi : ℝ) ≤ b.hi := by exact_mod_cast u
  exact ⟨vb, hl.trans h.mem.1, h.mem.2.trans hu⟩

theorem transport {a b : Spatial.Output p} (h : Encloses x a)
    (i : refines a b = true) : Encloses x b := by
  simp only [refines, Bool.and_eq_true] at i
  obtain ⟨⟨⟨fs, fz⟩, gs⟩, gz⟩ := i
  exact ⟨enlarge h.fs fs, enlarge h.fz fz, enlarge h.gs gs, enlarge h.gz gz⟩

theorem slope12 (h : Encloses x row12) : |M x| < 1/10^10 := by
  have m := slope h accepted12.2
  rw [show (100 : ℝ) / Compact.scale 12 = 1/10^10 by norm_num [Compact.scale]] at m
  exact m

theorem slope31 (h : Encloses x row31) : |M x| < 1/10^29 := by
  have m := slope h accepted31
  rw [show (100 : ℝ) / Compact.scale 31 = 1/10^29 by norm_num [Compact.scale]] at m
  exact m

/-- The two shared rows still need four separate real enclosure proofs. -/
theorem five (wl : Encloses wideLo row12) (wh : Encloses wideHi row12)
    (sl : Encloses seedLo row31) (sh : Encloses seedHi row31) :
    part false G wideHi < -1/20 ∧
    -(1/10^10) < M wideLo ∧ M wideHi < 1/10^10 ∧
    -(1/10^29) < M seedLo ∧ M seedHi < 1/10^29 := by
  exact ⟨top wh accepted12.1, (abs_lt.mp (slope12 wl)).1, (abs_lt.mp (slope12 wh)).2,
    (abs_lt.mp (slope31 sl)).1, (abs_lt.mp (slope31 sh)).2⟩

theorem checks (wl : Encloses wideLo row12) (wh : Encloses wideHi row12)
    (sl : Encloses seedLo row31) (sh : Encloses seedHi row31) :
    (∀ p ∈ wide, part false G p < -1/20) ∧
    (∀ p ∈ wide, |M p| < 1/10^10) ∧ ∀ p ∈ seed, |M p| < 1/10^29 := by
  obtain ⟨v, a, b, c, d⟩ := five wl wh sl sh
  exact Station.slopeChecksOfCorners v a b c d

end Domino.Motif.Eight.EndpointDet
