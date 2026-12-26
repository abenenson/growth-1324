import Growth1324.Upper.Prices.Letters.LowerEstimate

open Charge Contour StanleyWilf RootCut RootBinding Scan
noncomputable section
namespace PriceTests

def leaf := Forest.node .nil .nil
def twig := Forest.node leaf .nil
def skew := twig.join leaf

theorem reverseRoots : skew.mirror.path ≠ skew.path ∧
    (Placement.tokens skew).flatMap Placement.block = skew.mirror.path := by
  exact ⟨by decide,Placement.decomposes _⟩

theorem trueOpen : charges [] [true] = [] ∧ charges [] [false] = [] ∧
    ForestScan.finalStack [] [true] ≠ [] ∧ charges [] leaf.path = [[]] := by
  exact ⟨rfl,rfl,by decide,rfl⟩

theorem duplicates : charges [] (leaf.join leaf).path = [[],[]] ∧
    charges [] (leaf.join leaf).path ≠ [[]] := by
  exact ⟨rfl,by decide⟩

theorem oldest : expire loop = some (List.replicate 10 true) ∧
    expire loop ≠ some [true] ∧ O loop = loop := by
  exact ⟨rfl,by decide,loopFixed⟩

theorem noEarly : expire (O^[9] []) = none ∧ O (O^[9] []) = loop := by
  exact ⟨rfl,rfl⟩

theorem noRecovery : C^[10] (O loop) = [] ∧ C^[9] (O loop) ≠ [] ∧
    charges (C^[10] (O loop)) [false] = [] := by
  rw [loopFixed]
  exact ⟨rfl,by decide,rfl⟩

theorem youngest : due (O (O [])) false = some [] ∧ due (O (O [])) false ≠ some [true] ∧
    due (C (O (O []))) false = some leaf.path := by
  exact ⟨rfl,by decide,rfl⟩

theorem completed : child (O (O [])) = leaf.path ∧ child (O (O [])) ≠ [true] ∧
    child (C (O (O []))) = leaf.path := by
  exact ⟨rfl,by decide,rfl⟩

theorem lostPrefix {H : Word → ℝ} (hp : Prices H) {s : Stack} (r : Reach s)
    {w} (e : expire s = some w) (neq : paid (rate H) s ≠ paid (rate H) (O s)) :
    toll (rate H) s true ≠ H w := by
  obtain ⟨_,p,q⟩ := lapse hp r e
  intro z
  rw [← z] at q
  exact neq (mul_left_cancel₀ p.ne' q)

theorem noBadGauge {b : Bias} {H : Graph.Word → ℚ} {g : Stack → ℚ} {y : ℚ} (bad : g [] ≠ (1 : ℚ)) : ¬ Tests b H g y := by
  exact fun t => bad t.unit

theorem noZeroRate {b H g} : ¬ Tests b H g 0 := by
  exact fun t => (lt_irrefl _) t.positive

theorem noDeadStart {b : Bias} {H : Graph.Word → ℚ} {g : Stack → ℚ} {y : ℚ} (hp : Prices (height H)) (h : b.q (enter start) = 0) :
    ¬ Tests b H g y := by
  intro t
  have z := t.ordinary (enter start) rfl
  rw [h,zero_mul,zero_mul] at z
  have p : 0 < val H (O (enter start).val) :=
    Rat.cast_pos (K := ℝ) |>.mp (heightPos hp (Reach.up .nil))
  exact (mul_pos (mul_pos t.positive p) (t.pos (advance (enter start)))).not_ge z

theorem noLowClose {b : Bias} {H : Graph.Word → ℚ} {g : Stack → ℚ} {y : ℚ} (bad : (1 - b.q (advance (enter start))) *
    g (O []) < g []) : ¬ Tests b H g y := by
  exact fun t => bad.not_ge (t.close (advance (enter start)) (by decide))

theorem noLowExpiry {b : Bias} {H : Graph.Word → ℚ} {g : Stack → ℚ} {y : ℚ}
    (i : State) (w : Word) (eq : expire i.val = some w)
    (bad : c b * b.q i * val H i.val * g i.val <
      y * H (bits w) * val H (O i.val) * g (O i.val)) : ¬ Tests b H g y := by
  exact fun t => bad.not_ge (t.expiring i w eq)

theorem noNonUnit {H : Word → ℝ} (hp : Prices H) (bad : H [] ≠ 1) :
    rate H [] ≠ 1 := by
  have e := priceShort H (goodKey hp) .nil (by decide)
  change rate H [] * 1 = H [] at e
  rw [mul_one] at e
  exact fun z => bad (e.symm.trans z)

theorem emptyInput {n} (e : Site ≃ Fin n) (b : Bias) (α : ℚ) (x : Bounds.Inputs .nil) :
    probability e b α (SourceOrder.run x.val) (e start) = 1 := by
  rw [(firstEmpty x).2.2,probability]

theorem emptyWeight (α y : ℚ) (H : Graph.Word → ℚ) (f : Forest) :
    (multiplicity f .nil : ℝ) * term α y H f .nil = (α : ℝ)^vertices f := by
  rw [emptyUnique,emptyTerm,Nat.cast_one,one_mul]

theorem singleStop {n} (e : Site ≃ Fin n) (b : Bias) (α : ℚ) :
    probability e b α (SourceOrder.run (emptyOutput leaf).val.val) (e start) = α := by
  rw [exactSource]
  change α^1 * (1-α)^0 * (1 : ℚ) = α
  simp

theorem noContinuation {n} (e : Site ≃ Fin n) (b : Bias)
    (x : SourceOrder.Source) (h : 0 < vertices x.second) :
    probability e b 1 (SourceOrder.run x) (e start) = 0 := by
  rw [exactSource,sub_self,zero_pow h.ne',mul_zero,zero_mul]

end PriceTests
