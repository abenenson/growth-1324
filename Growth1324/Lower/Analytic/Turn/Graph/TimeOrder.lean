module

public import Growth1324.Lower.Analytic.Turn.Station.ValueGraph
public import Growth1324.Lower.Analytic.Turn.Divisors.LocalTurnBox

/-! # Time ordering after eliminating the vertical coordinate -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Set Filter Topology Weights
noncomputable section

def height := Classical.choose (zeroGraph8 WideTime.path)

theorem graph : Graph height := by
  exact Classical.choose_spec (zeroGraph8 WideTime.path)

def lift (s t : ℝ) : Point := pt (s,t) (height (s,t))
def lossAt (s t : ℝ) := F (lift s t)

variable {s t r u : ℝ}

theorem liftMem (p : (s,t) ∈ base) : lift s t ∈ domain := by
  exact mem_domain p (graph.val _ p)

theorem liftZero (p : (s,t) ∈ base) : G (lift s t) = 0 := by
  exact graph.eqn _ p

theorem liftLe (p : (s,t) ∈ base) (q : (r,u) ∈ base) (a : s ≤ r) (b : t ≤ u) :
    lift s t ≤ lift r u := by
  exact ⟨a,b,graph.mono p q ⟨a,b⟩⟩

theorem clockGain {z w : ℝ} (p : (s,t,z) ∈ domain) (q : (s,u,w) ∈ domain)
    (a : t ≤ u) (b : z ≤ w) :
    F (s,t,z) + chosen.x*(u-t) ≤ F (s,u,w) := by
  have e := ordered_remainder.extra.1.base.mono (domain_rect p) (domain_rect q) ⟨le_rfl,a,b⟩
  simp only [extraF,S,T] at e
  have pos : 0 < chosen.ell := lt_trans (by norm_num) ell_lower
  have k := mul_nonneg (mul_nonneg (sub_nonneg.mpr a) pos.le) (sq_nonneg s)
  linarith only [e,k]

theorem lossStrict (hs : s ∈ Icc 0 finish) : StrictMonoOn (lossAt s) (Icc 0 thi) := by
  intro t ht u hu a
  have p : (s,t) ∈ base := ⟨⟨hs.1,ht.1⟩,hs.2,ht.2⟩
  have q : (s,u) ∈ base := ⟨⟨hs.1,hu.1⟩,hs.2,hu.2⟩
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos x_pos (sub_pos.mpr a)))
    (clockGain (liftMem p) (liftMem q) a.le (graph.mono p q ⟨le_rfl,a.le⟩))

theorem support (p : (s,t) ∈ base) (q : (r,t) ∈ base) :
    lossAt s t + M (lift s t)*(r-s) + t*chosen.ell*(r-s)^2 ≤ lossAt r t := by
  refine support8 WideTime.path (liftMem p) (liftMem q) rfl ?_ (liftZero p) (liftZero q)
  exact (le_total s r).imp (fun a ↦ liftLe p q a le_rfl) (fun a ↦ liftLe q p a le_rfl)

theorem bottom (hs : s ∈ Icc 0 finish) : lossAt s 0 = -s := by
  have p : (s,(0:ℝ)) ∈ base :=
    ⟨⟨hs.1,le_rfl⟩,hs.2,(geometry.2.2.2.2.2.1.trans geometry.2.2.2.2.2.2.1).le⟩
  let z := height (s,0)
  have an := (ordered_remainder.base.an _ (domain_rect (liftMem p))).differentiableAt
  have j : DifferentiableAt ℝ kernel8 (s,0,z) := by
    rw [show kernel8 = fun y ↦ 1-Y y + T y*Y y + T y*chosen.ell*S y*Y y + remainder y from
      funext decompose]
    have y : DifferentiableAt ℝ Y (s,0,z) := dy.differentiableAt
    have m : DifferentiableAt ℝ S (s,0,z) := ds.differentiableAt
    have t : DifferentiableAt ℝ T (s,0,z) := dt'.differentiableAt
    exact (((y.const_sub 1).add (t.mul y)).add (((t.mul_const _).mul m).mul y)).add an
  have d : HasDerivAt (fun a : ℝ ↦ (s,(0:ℝ),a)) (0,0,1) z :=
    (hasDerivAt_const z _).prodMk ((hasDerivAt_const z _).prodMk (hasDerivAt_id' z))
  have k : partialA kernel8 (s,0,z) = -1 := by
    refine (j.hasFDerivAt.comp_hasDerivAt z d).unique ?_
    simpa [Function.comp_def,kernel8,recovered,Weights.J,Weights.H,Weights.dl,Weights.dt,
      Weights.dll] using (hasDerivAt_id' z).const_sub (1:ℝ)
  change chosen.x*0*(1+s)+s*partialA kernel8 (s,0,z) = -s
  rw [k]
  ring

end
end Domino.Motif.Eight.Trajectory
