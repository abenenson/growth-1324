module

public import Growth1324.Lower.Analytic.Turn.Grid.StationaryOutputs

/-! # Integer determinant tests for the scaled reduced slope -/
@[expose] public section
namespace Domino.Motif.Eight.EndpointDet
open Station Spatial
set_option maxHeartbeats 500000

variable {p : ℕ} {x : Point} {d : Spatial.Output p}

def valid (c : Compact.Cell p) : Bool :=
  c.ok && decide (c.lo ≤ c.hi)

def ordered (a : Spatial.Output p) : Bool :=
  valid a.fs && valid a.fz && valid a.gs && valid a.gz

def low (a : Spatial.Output p) : ℤ :=
  a.fz.lo * a.gs.lo - (a.fs.lo + 100) * a.gz.lo

def high (a : Spatial.Output p) : ℤ :=
  (a.fs.hi - 100) * a.gz.hi - a.fz.hi * a.gs.hi

def vertical (a : Spatial.Output p) : ℤ :=
  -20 * a.gz.hi - Compact.scale p

def accept (a : Spatial.Output p) : Bool :=
  ordered a && decide (0 ≤ a.fz.lo ∧ 0 ≤ a.gs.lo ∧ a.gz.hi < 0 ∧ 0 < low a ∧ 0 < high a)

def acceptTop (a : Spatial.Output p) : Bool :=
  ordered a && decide (0 < vertical a)

/-- Negating the vertical derivative reverses its endpoints. -/
theorem sandwich (e : Encloses x d)
    (hb : 0 ≤ d.fz.lo) (hc : 0 ≤ d.gs.lo) (hg : d.gz.hi < 0) :
    (d.fs.lo : ℝ) + (d.fz.lo : ℝ) * d.gs.lo / (-(d.gz.lo : ℝ)) ≤ M x * Compact.scale p ∧
    M x * Compact.scale p ≤ (d.fs.hi : ℝ) + (d.fz.hi : ℝ) * d.gs.hi / (-(d.gz.hi : ℝ)) := by
  have b := e.fz.mem
  have c := e.gs.mem
  have g := e.gz.mem
  have bn : (0 : ℝ) ≤ d.fz.lo := by exact_mod_cast hb
  have cn : (0 : ℝ) ≤ d.gs.lo := by exact_mod_cast hc
  have gn : (d.gz.hi : ℝ) < 0 := by exact_mod_cast hg
  have hs := Compact.Cell.pos p
  have ng : part false G x < 0 := by
    by_contra! hn
    exact (g.2.trans_lt gn).not_ge (mul_nonneg hn hs.le)
  have eq : M x * Compact.scale p = part true F x * Compact.scale p +
      (part false F x * Compact.scale p) * (part true G x * Compact.scale p) /
      (-(part false G x * Compact.scale p)) := by
    unfold M
    field_simp
    ring
  rw [eq]
  have b0 := bn.trans b.1
  have c0 := cn.trans c.1
  have bh := b0.trans b.2
  constructor
  · exact add_le_add e.fs.mem.1 (div_le_div₀ (mul_nonneg b0 c0)
      (mul_le_mul b.1 c.1 cn b0) (neg_pos.mpr (g.2.trans_lt gn)) (neg_le_neg g.1))
  exact add_le_add e.fs.mem.2 (div_le_div₀ (mul_nonneg bh (c0.trans c.2))
    (mul_le_mul b.2 c.2 c0 bh) (neg_pos.mpr gn) (neg_le_neg g.2))

theorem slope (e : Encloses x d) (ok : accept d = true) :
    |M x| < 100 / (Compact.scale p : ℝ) := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨_, hb, hc, hg, hl, hu⟩ := ok
  have bounds := sandwich e hb hc hg
  have gn : (d.gz.hi : ℝ) < 0 := by exact_mod_cast hg
  have gl := (e.gz.mem.1.trans e.gz.mem.2).trans_lt gn
  have hs := Compact.Cell.pos p
  rw [abs_lt, ← neg_div, div_lt_iff₀ hs, lt_div_iff₀ hs]
  constructor
  · refine lt_of_lt_of_le ?_ bounds.1
    unfold low at hl
    have h : (0 : ℝ) < (d.fz.lo : ℝ) * d.gs.lo - ((d.fs.lo : ℝ) + 100) * d.gz.lo := by
      exact_mod_cast hl
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ (neg_pos.mpr gl)]
    linarith only [h]
  refine lt_of_le_of_lt bounds.2 ?_
  unfold high at hu
  have h : (0 : ℝ) < ((d.fs.hi : ℝ) - 100) * d.gz.hi - (d.fz.hi : ℝ) * d.gs.hi := by
    exact_mod_cast hu
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (neg_pos.mpr gn)]
  linarith only [h]

theorem top (e : Encloses x d) (ok : acceptTop d = true) :
    part false G x < -1/20 := by
  have hv : 0 < vertical d := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  unfold vertical at hv
  have h : (0 : ℝ) < -20 * (d.gz.hi : ℝ) - Compact.scale p := by exact_mod_cast hv
  apply lt_of_mul_lt_mul_right _ (Compact.Cell.pos p).le
  linarith only [e.gz.mem.2, h]

end Domino.Motif.Eight.EndpointDet
