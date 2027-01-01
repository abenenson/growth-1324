module

public import Growth1324.Lower.TreeCoefficients.Recipe

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open BlockRenewal MaskedJoins MaskedJoins.ReadingMap TreeGaps
open scoped ENNReal Classical
noncomputable section
variable {B : Library} [Finite (Index B)] {L : ReadingMap B} {h : ℚ}
  {v : Values B} {t : Table B}

theorem repeat_sound (hh : PriceOK (h : ℝ)) (hv : Inside v) {A H : Forest}
    (l : Listing (Index B)) (x : Index B → Label B)
    (u : ∀ i, Accounts h t v (x i) (L.peel h A H (L.forest i.val))) :
    Accounts h t v (repeatLabel A l x) (L.close h A H []) := by
  have s := Matches.sum l (f := fun i => Label.mul (.input i) (x i))
    (g := fun i => nn v i * total v (L.peel h A H (L.forest i.val)))
    (h := h) (t := t) (v := v) fun i =>
      Matches.mul ⟨hv.1 i,rfl⟩ (u i)
  rw [Accounts,L.eliminate_zero hh.1,L.return_factor hh.1.le hh.2 hv.1 hv.2]
  unfold repeatLabel
  by_cases a : A = []
  · simp only [ite_eq_left a,one_mul]
    exact s
  · simp only [ite_eq_right a]
    exact Matches.mul ⟨inv_nonneg.mpr (sub_nonneg.mpr
      ((discount_bounds hh.1.le hh.2 hv.1).2.trans hv.2.le)),rfl⟩ s

omit [Finite (Index B)] in
theorem initial_split (L : ReadingMap B) (u : ℝ) (i : Index B) :
    L.initialSeries u i = fun J => ENNReal.ofReal (u^i.val.length) *
      (L.opening u [] (L.forest i.val) [] false J + L.close u [] (L.forest i.val) [] J) := by
  have ne : [] ++ L.forest i.val ≠ [] := by simpa [forest] using i.property.1
  funext J
  unfold initialSeries opening close
  rw [live_split (Or.inl ne)]

omit [Finite (Index B)] in
theorem Accounts.guard_dec {x : Label B} {s : Series B} {u : ℝ}
    (a : Accounts u t v x s) (P : Prop) [Decidable P] :
    Accounts u t v (.guard P x) (fun J => if P then s J else 0) := by
  by_cases e : P
  · simpa only [Label.guard,ite_eq_left e] using a
  · simp only [Label.guard,ite_eq_right e]
    exact Accounts.zero

omit [Finite (Index B)] in
theorem peel_sound (hh : PriceOK (h : ℝ)) (a : Tree) (A H S : Forest)
    {x y z : Label B} (b : Accounts h t v x (L.base h A H S true))
    (u : Accounts h t v y (L.peel h A H S))
    (w : Accounts h t v z (L.moves h A H S (children a))) :
    Accounts h t v (.scale (off h A)
      (.add (.guard ([] = children a) (.add x (.scale (allow A S) y))) z))
      (L.peel h A H (a::S)) := by
  have next := b.add (u.scale (allow_eq A S) (permit_nn A S))
  have piece := (next.guard_dec ([] = children a)).add w
  rw [peel]
  exact piece.scale (off_eq h A) (factor_nn hh.1 A)

theorem Recipe.sound (hh : PriceOK (h : ℝ)) (hv : Inside v) (t : Table B)
    {j : Task B} {x : Label B} (w : Recipe L h j x) :
    Accounts h t v x (j.series L h) := by
  induction w with
  | @start i x y _ _ a b =>
    rw [Task.series,initial_split L (h : ℝ) i]
    have eq : ((h^i.val.length : ℚ) : ℝ) = (h : ℝ)^i.val.length := by simp
    exact (a.add b).scale eq (pow_nonneg hh.1.le i.val.length)
  | @rest A H S p _ _ _ _ a b =>
    rw [Task.series,funext (L.resume (h := (h : ℝ)) (p := p) A H S)]
    exact a.add (b.scale (allow_eq A S) (permit_nn A S))
  | @terminal H p =>
    rw [Task.series,base,ite_eq_left (And.intro rfl rfl)]
    exact Accounts.delta H
  | proceed ne _ a =>
    rw [Task.series,base,ite_eq_right ne]
    exact a
  | empty => rw [Task.series,L.empty_open]; exact Accounts.zero
  | enter _ a =>
    rw [Task.series,L.enter hh.1]
    have eq : ((h⁻¹ : ℚ) : ℝ) = (h : ℝ)⁻¹ := by simp
    exact a.scale eq (inv_nonneg.mpr hh.1.le)
  | blocked => rw [Task.series,L.no_open]; exact Accounts.zero
  | promoteRoot _ a => rw [Task.series,L.promote_entry hh.1]; exact a
  | @close A H S _ _ _ _ a b =>
    rw [Task.series,funext (L.eliminate hh.1 A H S)]
    exact a.add (b.scale (back_eq h A S) (loop_nn hh.1.le A S))
  | @restart A H l x _ u =>
    exact repeat_sound (L := L) (A := A) (H := H) hh hv l x u
  | nil => rw [Task.series,peel]; exact Accounts.zero
  | @cons a A H S _ _ _ _ _ _ b u w =>
    exact peel_sound (L := L) hh a A H S b u w
  | @moves A H S D l x _ u =>
    exact Accounts.sum l (f := fun d => Label.guard (d.val.child = D) (x d))
      (g := fun d : Shift A H => fun J =>
      if d.val.child = D then L.remnant h d.val.active d.val.tail S true J else 0)
      (fun d => (u d).guard_dec (d.val.child = D))

theorem Recipe.numerator {r : ℚ} (hp : PriceOK (1-(r : ℝ))) (hv : Inside v)
    (t : Table B) {i : Index B} {x : Label B} (w : Recipe L (1-r) (.start i) x) :
    x.eval (1-r) t v = L.num hp v i := by
  have e : ((1-r : ℚ) : ℝ) = 1 - (r : ℝ) := by simp
  have a := w.sound (by rwa [e]) hv t
  rw [e,Task.series,Accounts,← L.primitive_sum (sub_pos.mp hp.1)] at a
  have b := L.both_directions hp hv i
  have eq := a.2.trans b.2.symm
  exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff b.1).mp eq.le)
    ((ENNReal.ofReal_le_ofReal_iff a.1).mp eq.ge)

end
end Growth1324.Lower.TreeCoefficients
