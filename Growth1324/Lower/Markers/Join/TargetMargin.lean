module

public import Growth1324.Lower.Check.CommonReciprocal

/-! # From the closed bound to the strict one

`SiteProof.mass_bound` assumes `stanleyWilf1324 * rate g < 1`. At the exact target grid
this says nothing when the limit equals the target, so that route proves only a closed
bound.

The analytic half has room to spare. `beta8` lies `1/10^8` below the baseline at `reciprocal8`,
so one positive slope excludes smallness at every rate `z` with `reciprocal8 < (1+1/10^8)*z`.
A finite half at a grid strictly above the target and inside that window gives the strict
bound. That finite half is a hypothesis here. It does not follow from the one at the target. -/
@[expose] public section
namespace Domino.Motif.Join
open Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Transport Transport.Gibbs Column Eight Eight.Trajectory
noncomputable section

/-! ## 1. Grids that the unchanged slope can reach -/

/-- Strictly above the target grid and inside the analytic margin. -/
def Window (g : ℕ) : Prop := grid < g ∧ g*10^8 < grid*(10^8+1)

theorem window_next : Window (grid+1) :=
  ⟨by norm_num [grid],by norm_num [grid]⟩

/-- The target 11.0000011. -/
theorem window_round : Window (110000011*10^17) :=
  ⟨by norm_num [grid],by norm_num [grid]⟩

/-- The target 11.00001 is too far away for the margin in `beta8`. -/
theorem window_far : ¬ Window (1100001*10^19) := by
  rintro ⟨_,h⟩
  norm_num [grid] at h

theorem window_self : ¬ Window grid := fun h ↦ lt_irrefl _ h.1

theorem Window.pos {g : ℕ} (w : Window g) : 0 < g := (Nat.zero_le _).trans_lt w.1

theorem unit_real : ((Checker.Direct.unit : ℕ):ℝ) = 10^24 := by
  norm_num [Checker.Direct.unit]

theorem grid_real : (grid:ℝ) = 11000001*10^18 := by norm_num [grid]

theorem rate_pos_of {g : ℕ} (hg : 0 < g) : 0 < Cuts.rate g := by
  have p : (0:ℝ) < g := by exact_mod_cast hg
  have u : (0:ℝ) < (Checker.Direct.unit : ℕ) := by norm_num [Checker.Direct.unit]
  exact div_pos u p

theorem near_rate {g : ℕ} (w : Window g) : reciprocal8 < (1+1/10^8)*Cuts.rate g := by
  have hg : (0:ℝ) < g := by exact_mod_cast w.pos
  have k : (g:ℝ)*10^8 < (grid:ℝ)*(10^8+1) := by exact_mod_cast w.2
  have e : (1+1/10^8)*Cuts.rate g = (1+1/10^8)*10^24/(g:ℝ) := by
    unfold Cuts.rate
    rw [unit_real]
    ring
  rw [grid_real] at k
  rw [e,reciprocal8,lt_div_iff₀ hg]
  linarith only [k]

/-- The strict grid has the smaller rate. Smallness there is the weaker statement, so a bare
exclusion at `reciprocal8` does not reach it. -/
theorem rate_lt {g : ℕ} (w : Window g) : Cuts.rate g < reciprocal8 := by
  have hg : (0:ℝ) < g := by exact_mod_cast w.pos
  have k : (grid:ℝ) < g := by exact_mod_cast w.1
  rw [grid_real] at k
  unfold Cuts.rate
  rw [unit_real,reciprocal8,div_lt_iff₀ hg]
  linarith only [k]

theorem target_lt {g : ℕ} (above : grid < g) :
    (11000001/1000000 : ℝ) < (g:ℝ)/(Checker.Direct.unit : ℕ) := by
  have k : (grid:ℝ) < g := by exact_mod_cast above
  rw [grid_real] at k
  rw [unit_real,lt_div_iff₀ (by norm_num)]
  linarith only [k]

theorem below_at {g : ℕ} (hg : 0 < g) {L : ℝ} (h : L < (g:ℝ)/(Checker.Direct.unit : ℕ)) :
    L*Cuts.rate g < 1 := by
  have p : (0:ℝ) < g := by exact_mod_cast hg
  have u : (0:ℝ) < (Checker.Direct.unit : ℕ) := by norm_num [Checker.Direct.unit]
  calc
    L*Cuts.rate g < (g:ℝ)/(Checker.Direct.unit : ℕ)*Cuts.rate g :=
      mul_lt_mul_of_pos_right h (rate_pos_of hg)
    _ = 1 := by
      unfold Cuts.rate
      rw [div_mul_div_comm,mul_comm (g:ℝ),div_self (mul_pos u p).ne']

/-! ## 2. The same slope at a smaller rate -/

variable {m : Menu}

/-- The conclusion of the finite slope tests at the pin. It keeps the margin. -/
abbrev Rising (law : Frozen m) : Prop :=
  0 < endpointSlope law (beta8 law actual.point.2.1)
    actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope

/-- `log (reciprocal8/z) < 1/10^8` is all that the comparison needs. -/
theorem margin (law : Frozen m) {z T : ℝ} (hz : 0 < z) (hT : 0 < T)
    (near : reciprocal8 < (1+1/10^8)*z) : beta8 law T < law.baseline z T := by
  have hr : (0:ℝ) < reciprocal8 := by norm_num [reciprocal8]
  have q : reciprocal8/z < 1+1/10^8 := (div_lt_iff₀ hz).mpr near
  have l := Real.log_le_sub_one_of_pos (div_pos hr hz)
  have c : reciprocal8/z*(z*law.base/T) = reciprocal8*law.base/T := by
    rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ hz.ne']
  have s : Real.log (reciprocal8*law.base/T) =
      Real.log (reciprocal8/z)+Real.log (z*law.base/T) := by
    rw [← c,Real.log_mul (div_pos hr hz).ne' (div_pos (mul_pos hz law.positive) hT).ne']
  change Real.log (reciprocal8*law.base/T)-1/10^8 < Real.log (z*law.base/T)
  linarith only [q,l,s]

/-- One positive slope excludes smallness at every rate in the margin. -/
theorem heavyNear (law : Frozen m) {z : ℝ} (hz : 0 < z)
    (near : reciprocal8 < (1+1/10^8)*z) (pos : Rising law) : ¬ law.Small z :=
  heavyAtActual law hz (margin law hz actual.cert.turn.size_pos near) pos

theorem heavyWindow (law : Frozen m) {g : ℕ} (w : Window g) (pos : Rising law) :
    ¬ law.Small (Cuts.rate g) :=
  heavyNear law (rate_pos_of w.pos) (near_rate w) pos

/-! ## 3. What a strict conclusion stores -/

/-- Both halves name one law and one grid. The grid is strictly above the target. -/
structure StrictCore where
  menu : Menu
  law : Frozen menu
  g : ℕ
  above : grid < g
  small : stanleyWilf1324*Cuts.rate g < 1 → law.Small (Cuts.rate g)
  heavy : ¬ law.Small (Cuts.rate g)

theorem StrictCore.bound (x : StrictCore) :
    (x.g:ℝ)/(Checker.Direct.unit : ℕ) ≤ stanleyWilf1324 :=
  le_of_not_gt fun h ↦ x.heavy (x.small (below_at ((Nat.zero_le _).trans_lt x.above) h))

theorem StrictCore.gt (x : StrictCore) : (11000001/1000000 : ℝ) < stanleyWilf1324 :=
  (target_lt x.above).trans_le x.bound

/-! ## 4. The finite half at a named grid -/

/-- The premises of `SiteProof.mass_bound` except the assumption on the limit. The grid is an
index, so data at one grid cannot be read as data at another. -/
structure SiteHalf (t : Frozen m) (g : ℕ) where
  κ : Type
  [fin : Fintype κ]
  B : Prices κ
  A : Assignment m B
  r : ℝ
  root : SmallRoot g r
  test : B.Checked (Cuts.rate g) (den g r)
  x : κ → ℝ
  y : κ → ℝ
  range : ∀ i, project (x i) (y i) ∈ scores
  score : ∀ i j, B.score i j = x i*x j+y i*y j
  sites : ∀ a : Fin 80, SiteProof A g r t (fun i ↦ project (x i) (y i)) a

namespace SiteHalf
variable {t : Frozen m} {g : ℕ}

theorem small (h : SiteHalf t g) (low : stanleyWilf1324*Cuts.rate g < 1) :
    t.Small (Cuts.rate g) := by
  let := h.fin
  intro i j ij u sizes
  exact SiteProof.mass_bound h.root low h.test h.x h.y h.range h.score h.sites ij u sizes

/-- At the exact target grid this is all that follows. -/
theorem closed (h : SiteHalf t grid) (pos : Rising t) :
    (11000001/1000000 : ℝ) ≤ stanleyWilf1324 := by
  let := h.fin
  exact oneLaw h.root h.test h.x h.y h.range h.score h.sites pos

def core (h : SiteHalf t g) (w : Window g) (pos : Rising t) : StrictCore :=
  ⟨m,t,g,w.1,h.small,heavyWindow t w pos⟩

/-- The finite half in the window and the unchanged slope give the strict bound. -/
theorem strict (h : SiteHalf t g) (w : Window g) (pos : Rising t) :
    (11000001/1000000 : ℝ) < stanleyWilf1324 := (h.core w pos).gt

end SiteHalf

section Route
variable {κ : Type} [Fintype κ] {B : Prices κ} {A : Assignment m B} {g : ℕ} {r : ℝ}
  {t : Frozen m}

/-- The argument order of `oneLaw`, with the grid made explicit through `Window`. -/
theorem strictLaw (w : Window g) (hr : SmallRoot g r)
    (test : B.Checked (Cuts.rate g) (den g r))
    (x y : κ → ℝ) (rangeX : ∀ i, project (x i) (y i) ∈ scores)
    (score : ∀ i j, B.score i j = x i*x j+y i*y j)
    (E : ∀ a : Fin 80, SiteProof A g r t (fun i ↦ project (x i) (y i)) a) (pos : Rising t) :
    (11000001/1000000 : ℝ) < stanleyWilf1324 :=
  SiteHalf.strict (t := t) (g := g) ⟨κ,B,A,r,hr,test,x,y,rangeX,score,E⟩ w pos

end Route

/-! ## 5. The gap itself -/

/-- At equality the premise on the limit is false at the target grid, so every finite result
implication requiring that premise holds vacuously. -/
theorem critical_excluded (e : stanleyWilf1324 = 11000001/1000000) :
    ¬ stanleyWilf1324*Cuts.rate grid < 1 := by
  rw [e,rate_eq]
  norm_num [reciprocal8]

/-- The closed bound leaves exactly one case. -/
theorem strict_iff_ne (le : (11000001/1000000 : ℝ) ≤ stanleyWilf1324) :
    (11000001/1000000 : ℝ) < stanleyWilf1324 ↔ stanleyWilf1324 ≠ 11000001/1000000 :=
  ⟨fun h ↦ h.ne',fun h ↦ lt_of_le_of_ne le h.symm⟩

/-- The logical shape with the target normalized to one. A finite implication at the target
and an exclusion with a margin on both sides are consistent with equality. -/
theorem margin_is_not_enough : ∃ (S : ℝ → Prop) (L : ℝ),
    (∀ a b : ℝ, a ≤ b → S b → S a) ∧ (L*1 < 1 → S 1) ∧
      (∀ x : ℝ, 1/2 ≤ x → ¬ S x) ∧ L = 1 :=
  ⟨fun x ↦ x < 1/2,1,fun _ _ ab h ↦ lt_of_le_of_lt ab h,fun h ↦ absurd h (by norm_num),
    fun _ h ↦ not_lt.mpr h,rfl⟩

end
end Domino.Motif.Join
