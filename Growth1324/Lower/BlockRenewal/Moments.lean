module

public import Growth1324.Lower.BlockRenewal.Renewal

@[expose] public section

/-! Real coordinates and the integer multiplicities of the rank choices.
Only sums without an a priori finite bound require extended values. -/
namespace Growth1324.Lower.BlockRenewal
open TreeGaps DecoratedStacks
open scoped ENNReal
noncomputable section
variable {D : Library} {H : ℕ} {r p : ℝ} {u : Block D → ℝ} {v α : Index D → ℝ}

def number {A C : Type} (f : A → C) (c : C) := Nat.card (Fiber f c)

theorem sum_number {A C : Type} [Finite A] (f : A → C) (w : C → ℝ) :
    (∑' a, w (f a)) = ∑' c, (number f c : ℝ) * w c := by
  have hs : Summable (fun a => w (f a)) := Summable.of_finite
  rw [← (hs.hasSum.tsum_fiberwise f).tsum_eq]
  apply tsum_congr
  intro c
  change (∑' a : Fiber f c, w (f a.val)) = _
  rw [tsum_congr (g := fun _ : Fiber f c => w c) (fun a => congrArg w a.property),
    tsum_const, nsmul_eq_mul]
  rfl

abbrev Over (b : Bool) (F : Block D) := Fiber (Reading.block (D := D) (b := b)) F
abbrev AtIndex (b : Bool) (I : Index D) := Fiber (Reading.index (D := D) (b := b)) I

/-- Number of actual choices, including all choices with coincident statistic. -/
def N (b : Bool) (F : Block D) (I : Index D) :=
  number (fun x : Over b F => x.val.index) I

theorem N_swap (b : Bool) (F : Block D) (I : Index D) :
    N b F I = number (fun x : AtIndex b I => x.val.block) F := by
  apply Nat.card_congr
  exact { toFun := fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩
          invFun := fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

def moment (u : Block D → ℝ) (J : Index D) : ℝ :=
  ∑' y : AtIndex false J, u y.val.block

def update (r : ℝ) (α : Index D → ℝ) (F : Block D) : ℝ :=
  B r F.val * ∑' x : Over true F, α x.val.index

theorem moment_count (u : Block D → ℝ) (J : Index D) :
    moment u J = ∑' G, u G * (N false G J : ℝ) := by
  rw [moment, sum_number (fun x : AtIndex false J => x.val.block) u]
  exact tsum_congr fun G => by rw [N_swap, mul_comm]

theorem update_count (r : ℝ) (α : Index D → ℝ) (F : Block D) :
    update r α F = B r F.val * ∑' I, (N true F I : ℝ) * α I := by
  rw [update, sum_number (fun x : Over true F => x.val.index) α]
  rfl

theorem update_nonneg (a : Subcritical r p) (ha : ∀ i, 0 ≤ α i) (F : Block D) :
    0 ≤ update r α F :=
  mul_nonneg (B_pos a.pos (a.lt.trans a.small) _).le (tsum_nonneg fun x => ha x.val.index)

def Moments (u : Block D → ℝ) (v : Index D → ℝ) := ∀ J, v J ≤ moment u J

structure Invariant (H : ℕ) (r : ℝ) (u : Block D → ℝ) (v : Index D → ℝ) : Prop where
  source_nonneg : ∀ a, 0 ≤ u a
  projected_nonneg : ∀ i, 0 ≤ v i
  major : Majorizes H r u
  moments : Moments u v

theorem initial_state (D : Library) (r : ℝ) : Invariant 0 r (0 : Block D → ℝ) 0 :=
  ⟨fun _ => le_rfl, fun _ => le_rfl, initial_majorant D r,
    fun _ => tsum_nonneg fun _ => le_rfl⟩

def U (v : Index D → ℝ) : ℝ := ∑' j : Fin D.m, v (flat j)

def yWeight (u : Block D → ℝ) (y : Reading D false) := nn u y.block

theorem moment_mass (hu : ∀ a, 0 ≤ u a) :
    nn (moment u) = mass Reading.index (yWeight u) := by
  funext J
  exact ENNReal.ofReal_tsum_of_nonneg (fun y : AtIndex false J => hu y.val.block)
    Summable.of_finite

theorem moment_lists (hu : ∀ a, 0 ≤ u a) (h : Moments u v) :
    pay (nn v) ≤ mass view (pay (yWeight u)) := by
  change pay (nn v) ≤ mass (List.map Reading.index) (pay (yWeight u))
  rw [mass_map, ← moment_mass hu]
  exact pay_mono fun J => ENNReal.ofReal_le_ofReal (h J)

def flatBlock (x : Σ j : Fin D.m, AtIndex false (flat j)) := x.2.val.block

theorem flatBlock_inj : Function.Injective (flatBlock (D := D)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have e : x.val = y.val :=
    (root_marks x.property).trans ((congrArg rootsOf h).trans (root_marks y.property).symm)
  have ij := flat_inj (x.property.symm.trans ((congrArg Reading.index e).trans y.property))
  subst j
  rw [Subtype.ext e]

theorem flat_bound (hu : ∀ a, 0 ≤ u a) (hv : ∀ i, 0 ≤ v i) (h : Moments u v) :
    U v ≤ ∑' a, u a := by
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hu), U,
    ENNReal.ofReal_tsum_of_nonneg (fun j => hv (flat j)) Summable.of_finite,
    ENNReal.ofReal_tsum_of_nonneg hu Summable.of_finite]
  apply le_trans _ (tsum_comp_le_tsum_of_injective flatBlock_inj (nn u))
  rw [tsum_sigma']
  apply tsum_le_tsum
  intro j
  apply (ENNReal.ofReal_le_ofReal (h (flat j))).trans
  exact (congrFun (moment_mass hu) (flat j)).le

theorem Invariant.strict (s : Invariant H r u v) (a : Subcritical r p) :
    U v < 1 := (flat_bound s.source_nonneg s.projected_nonneg s.moments).trans_lt
      (terminal s.source_nonneg s.major (Z_summable a H))

end
end Growth1324.Lower.BlockRenewal
