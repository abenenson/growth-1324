module

public import Growth1324.Lower.BlockRenewal.Moments
public import Growth1324.Lower.BlockRenewal.Contacts

@[expose] public section

/-!
# Positive block renewal

* `Library` supplies the true alphabet, supported projected lists and the
  order statistic on each rank choice. `Excludes` is the crossing obligation.
* `IsPrimitive` tests contacts and simultaneous cuts on the projected word.
  `retained_X` and `retained_Y` identify the ranks from roots and contacts.
  `Realization.injective` recovers all participating ranks. `assemble_inj`
  also recovers the source split and the trailing lists of untouched blocks.
* `initial_state`, `step`, `next_state` and `terminal` use real block weights.
  `moment_count` and `update_count` express the finite sums via multiplicities.
  `R` and `C` use positive sums in the extended nonnegative reals.
-/
namespace Growth1324.Lower.BlockRenewal
open TreeGaps DecoratedStacks
open scoped ENNReal
noncomputable section
variable {D : Library} {Q : Test D} {r p : ℝ} {H : ℕ}
variable {u : Block D → ℝ} {v α : Index D → ℝ}

/-- A contact across two pieces can only involve the last Y root of the
first piece and the first X root of the second. Both boundary tests hold
even when either opposite side is empty. -/
theorem piece_boundary (a b : Board D) (j : a.joined) :
    both (physical (a.cat b).x (glue (a.cat b).y)) a.s ∧
      both (fixed (a.cat b).x (a.cat b).y) a.s := by
  have x : Boundary (a.cat b).x (a.s.count true) := ⟨a.x,b.x,rfl,j.1⟩
  exact ⟨⟨x,⟨glue a.y,glue b.y,glue_append _ _,j.2⟩⟩,
    ⟨x,⟨a.y,List.prefix_append _ _,j.2.trans (glue_size _)⟩⟩⟩

theorem split_length (l : List (Block D)) : l.length ≤ (glue l).length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    change l.length + 1 ≤ (a.val ++ glue l).length
    rw [List.length_append]
    have := List.length_pos_of_ne_nil a.property.1
    omega

instance splitFinite (F : Forest) : Finite (Fiber (glue (D := D)) F) := by
  apply Set.finite_univ_iff.mp
  refine Set.Finite.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
    (finite_words (Set.finite_univ : (Set.univ : Set (Block D)).Finite) F.length)
  intro l _
  exact ⟨(split_length l.val).trans_eq (congrArg List.length l.property), fun _ _ => trivial⟩

theorem pay_real (hu : ∀ a, 0 ≤ u a) (l : List (Block D)) :
    0 ≤ (l.map u).prod ∧ pay (nn u) l = ENNReal.ofReal (l.map u).prod := by
  induction l with
  | nil => exact ⟨zero_le_one, ENNReal.ofReal_one.symm⟩
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ENNReal.ofReal_mul (hu a), pay_cons, ih.2]
    exact ⟨mul_nonneg (hu a) ih.1, rfl⟩

theorem R_real (hu : ∀ a, 0 ≤ u a) (F : Forest) :
    R u F = ENNReal.ofReal (∑' l : Fiber (glue (D := D)) F, (l.val.map u).prod) := by
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun l : Fiber (glue (D := D)) F => (pay_real hu l.val).1) Summable.of_finite]
  exact tsum_congr fun l : Fiber (glue (D := D)) F => (pay_real hu l.val).2

/-- One projected primitive. The list of lower blocks may be empty. -/
def C (Q : Test D) (p : ℝ) (v : Index D → ℝ) (I : Index D) : ℝ≥0∞ :=
  ∑' a : Prim Q I, ENNReal.ofReal (projectedV D p I.val (shapes a.val.1) a.val.2) *
    pay (nn v) a.val.1

def PrimitiveBound (Q : Test D) (p : ℝ) (v α : Index D → ℝ) : Prop :=
  ∀ I, nn α I ≤ C Q p v I * ENNReal.ofReal (1 - U v)⁻¹

abbrev Choices (Q : Test D) (x : Reading D true) :=
  Σ a : Prim Q x.index, Fiber view a.val.1

def lifted (Q : Test D) (r : ℝ) (u : Block D → ℝ) (x : Reading D true) :=
  ∑' c : Choices Q x, (Realization.board (Q := Q) ⟨x,c⟩).bill r (nn u)

theorem pay_dest (u : Block D → ℝ) (y : List (Reading D false)) :
    pay (yWeight u) y = pay (nn u) (dest y) := by
  simp only [pay, dest, List.map_map]
  rfl

theorem primitive_le (a : Subcritical r p) (hu : ∀ i, 0 ≤ u i) (m : Moments u v)
    (Q : Test D) (x : Reading D true) :
    ENNReal.ofReal (B r x.block.val) * C Q p v x.index ≤ lifted Q r u x := by
  rw [C, lifted, tsum_sigma', ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro t
  apply le_trans (mul_le_mul le_rfl
    (mul_le_mul le_rfl (moment_lists hu m t.val.1) zero_le zero_le) zero_le zero_le)
  rw [mass, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro y
  let z : Realization Q := ⟨x,t,y⟩
  have e := z.weight a.small
  change projectedV D p x.index.val (shapes (view y.val)) t.val.2 = _ at e
  rw [y.property] at e
  change ENNReal.ofReal (B r x.block.val) * (ENNReal.ofReal
    (projectedV D p x.index.val (shapes t.val.1) t.val.2) * pay (yWeight u) y.val)
    ≤ z.board.bill r (nn u)
  rw [e, pay_dest, Board.bill]
  exact mul_le_mul le_rfl (mul_le_mul
    (ENNReal.ofReal_le_ofReal (V_antitone z.joined a.lt.le a.small)) le_rfl zero_le zero_le)
    zero_le zero_le

/-- Each true trailing block uses its unique root reading. The sum over all
trailing blocks is at least the geometric factor `(1 - U v)⁻¹`. -/
theorem tails_le (s : Invariant H r u v) (a : Subcritical r p) :
    ENNReal.ofReal (1 - U v)⁻¹ ≤ ∑' l, pay (nn u) l := by
  have hu := s.source_nonneg
  have hv : 0 ≤ U v := tsum_nonneg fun j => s.projected_nonneg (flat j)
  rw [all_lengths, ENNReal.ofReal_inv_of_pos (sub_pos.mpr (s.strict a)),
    ENNReal.ofReal_sub _ hv, ENNReal.ofReal_one, ENNReal.inv_le_inv]
  apply tsub_le_tsub_left
  have e := ENNReal.ofReal_le_ofReal (flat_bound hu s.projected_nonneg s.moments)
  rw [ENNReal.ofReal_tsum_of_nonneg hu Summable.of_finite] at e
  exact e

theorem part_mass (Q : Test D) (r : ℝ) (u : Block D → ℝ) :
    mass (source (Q := Q)) (price r (nn u)) =
      mass Reading.block (fun x => lifted Q r u x * ∑' l, pay (nn u) l) := by
  classical
  funext F
  rw [mass_point, mass_point Reading.block, tsum_prod']
  calc
    _ = ∑' z : Realization Q, (z.board.bill r (nn u) * ∑' l, pay (nn u) l) *
          (if z.X.block = F then 1 else 0) := by
        apply tsum_congr
        intro z
        simp only [price, source]
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun _ => by by_cases e : z.X.block = F <;> simp [e]
    _ = _ := by
        rw [tsum_sigma']
        apply tsum_congr
        intro x
        simp only [Realization.X, lifted]
        rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun _ => by by_cases e : x.block = F <;> simp [e]

theorem update_mass (a : Subcritical r p) (ha : ∀ I, 0 ≤ α I) :
    nn (update r α) =
      mass Reading.block (fun x : Reading D true => ENNReal.ofReal (B r x.block.val) *
        nn α x.index) := by
  funext F
  rw [nn, update, ENNReal.ofReal_mul (B_pos a.pos (a.lt.trans a.small) _).le,
    ENNReal.ofReal_tsum_of_nonneg (fun x : Over true F => ha x.val.index) Summable.of_finite,
    ← ENNReal.tsum_mul_left, mass]
  exact tsum_congr fun x => by rw [x.property]; rfl

theorem block_le (a : Subcritical r p) (s : Invariant H r u v)
    (ha : ∀ I, 0 ≤ α I) (h : PrimitiveBound Q p v α) :
    nn (update r α) ≤ mass (source (Q := Q)) (price r (nn u)) := by
  rw [update_mass a ha, part_mass]
  apply mass_mono
  intro x
  apply (mul_le_mul le_rfl (h x.index) zero_le zero_le).trans
  rw [← mul_assoc]
  exact mul_le_mul (primitive_le a s.source_nonneg s.moments Q x) (tails_le s a)
    zero_le zero_le

/-- Raise the height by one using any nonnegative primitive lower weights.
The previous invariant itself guarantees the strict denominator bound. -/
theorem step (a : Subcritical r p) (legal : Excludes Q) (s : Invariant H r u v)
    (ha : ∀ I, 0 ≤ α I) (h : PrimitiveBound Q p v α) :
    Majorizes (H+1) r (update r α) :=
  renewal a legal s.major (block_le a s ha h)

theorem next_state (a : Subcritical r p) (legal : Excludes Q) (s : Invariant H r u v)
    (ha : ∀ I, 0 ≤ α I) (h : PrimitiveBound Q p v α) :
    Invariant (H+1) r (update r α) (moment (update r α)) :=
  ⟨update_nonneg a ha, fun _ => tsum_nonneg fun y => update_nonneg a ha y.val.block,
    step a legal s ha h, fun _ => le_rfl⟩

end
end Growth1324.Lower.BlockRenewal
