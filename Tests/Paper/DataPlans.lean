import Tests.Paper.DataStates

/-! # From the shared chain and local passes to the printed tests -/

namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind
open Domino.Checker Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Domino.Motif.Bind.Ticks.Real (ps seed)
open Domino.Motif.Bind.Ticks.Full (sheet)
noncomputable section

namespace SiteBounds

variable {d : Rep → ℚ} {t : MenuLaw} {c : Chain t} {h : GapState → ℚ}
variable (S : SiteBounds t c h) (L : Ledger LowerTop.assignment (weights d) Join.grid root8 c)
include S

theorem second : G2 h := by
  constructor
  · rintro (_ | ⟨i,G,b⟩) hv
    · have h0 : (0:ℝ) ≤ h none := S.star.symm ▸ c.positive 4
      exact_mod_cast h0
    change i ≤ 4 ∧ nonemptyLabel G at hv
    have h0 : (0:ℝ) ≤ h (some (i,G,b)) := by
      rw [S.atState]
      exact c.safe b G hv.2.1 hv.2.2 i hv.1
    exact_mod_cast h0
  have h1 : (h none : ℝ) ≤ 1 := S.star.trans_le c.start
  exact_mod_cast h1

include L
omit S

theorem empty_le : c.a ≤ aEmpty d := L.seed.trans_eq (seed_amount d)
theorem unit_le : c.b ≤ χ := L.unit.trans_eq empty_coefficient

include S

theorem fourth : G4 d h := by
  constructor
  · rw [S.star,← S.base]
    have fixed := (le_div_iff₀ (sub_pos.mpr c.strict)).mp c.fixed
    have more := mul_le_mul_of_nonneg_right (unit_le L) (c.positive 4)
    linarith only [fixed,empty_le L,more]
  intro G hg b
  have hh : (h none : ℝ) ≤ h (some (4,G,b)) :=
    S.star.trans_le (S.chain_lower hg le_rfl (by decide) b)
  exact_mod_cast hh

theorem fifth : G5 d h := by
  intro G hg b i hi
  rw [S.atState,S.atState,← S.rates]
  exact (c.payments b G hg.1 hg.2 i (by omega)).trans
    (add_le_add (empty_le L) (mul_le_mul_of_nonneg_right (unit_le L)
      (c.safe b G hg.1 hg.2 i (by omega))))

theorem sixth (plans : Plans LowerTop.assignment (weights d) Join.grid root8 c) : G6 d h := by
  intro G hg mode
  obtain ⟨P⟩ := plans mode G hg.1 hg.2
  obtain ⟨Z,finish⟩ := P.finish
  have pos := fun k (hk : k < nodes G) => S.max_pos hg mode hk
  have cmp := fun k (hk : k < nodes G) => S.max_le_cap hg mode hk
  refine ⟨P.H,max (Z.V (nodes G)) 0,⟨P.nn,P.start.trans
    (S.floor_least hg mode (size_pos hg.2)),?_⟩,?_,?_⟩
  · rintro (_ | k) hk lt
    · omega
    have past := P.earlier k lt _ (trace_at lt)
    have minfloor := S.floor_least hg mode lt
    have uk := pos _ lt
    have cap := cmp _ lt (Nat.succ_pos _)
    dsimp only at past ⊢
    by_cases nil : (entryAt G (k+1)).2 = .nil
    · rw [ite_eq_left nil] at past ⊢
      refine past.trans (max_le_max minfloor (sub_le_sub ?_ le_rfl))
      have nonneg : 0 ≤ c.a := by
        have fixed := (le_div_iff₀ (sub_pos.mpr c.strict)).mp c.fixed
        exact (le_trans (mul_nonneg (c.positive 4) (sub_nonneg.mpr c.strict.le)) fixed
          |> sub_nonneg.mp |> t.positive.le.trans)
      have hn := P.nn k (by omega)
      have le := add_le_add (empty_le L) (mul_le_mul_of_nonneg_right (unit_le L) hn)
      exact (div_le_div_of_nonneg_left (add_nonneg nonneg (mul_nonneg c.nonneg hn)) uk cap).trans
        (div_le_div_of_nonneg_right le uk.le)
    rw [ite_eq_right nil] at past ⊢
    obtain ⟨Q,step⟩ := past
    have barrier := Context.gap_barrier (entry_gap lt)
    have sz : nodes (entryAt G (k+1)).2 ≤ k+1 := by omega
    have value := value_of_pass L Q nil sz
      (W := u mode G) (fun j hj => pos j (hj.trans lt))
      (fun j hj => cmp j (hj.trans lt)) (fun j hj => P.nn j (hj.trans lt))
    refine ⟨_,value,step.trans (max_le_max minfloor (sub_le_sub ?_ le_rfl))⟩
    exact (div_le_div_of_nonneg_right (le_max_left _ _) (uk.trans_le cap).le).trans
      (div_le_div_of_nonneg_left (le_max_right _ _) uk cap)
  · simpa only [Nat.sub_self,Nat.zero_add] using
      value_of_pass L Z hg.2 le_rfl pos cmp P.nn
  rw [S.atState,← S.rates]
  exact finish.trans (le_max_left _ _)

end SiteBounds

end
end PaperLower
