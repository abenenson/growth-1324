import Tests.Paper.DataSources
import Growth1324.Lower.Finite.Prices.AllRowsPaid

/-! # The common rate law, prices and paid rows -/

namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind
open Domino.Checker Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Domino.Motif.Bind.Ticks.Real (ps seed)
open Domino.Motif.Bind.Ticks.Full (sheet)
noncomputable section

open Assembly

theorem storedLaw : L1 := by
  refine ⟨Rule.Real.menu.empty,Rule.Real.menu.singleton,Rule.Real.menu.closed,?_,
    law.positive,fun G h m i _ => law.above m G h.1 i⟩
  intro G hG F hF
  rcases List.mem_append.mp hF with h | h
  · exact Rule.Real.menu.internal G hG F h
  exact (List.mem_singleton.mp h).symm ▸ hG

theorem grid_rate : rate Join.grid = z := by rw [rate_frac]; norm_num [z,g]

theorem grid_den : den Join.grid root8 = g₀ := by
  rw [den_eq root_ok,grid_rate,g₀,χ]
  congr 1
  norm_num [z,g]

private theorem project_inside (i : Rep) : X i ∈ Transport.scores := by
  have h := range_sound (SourceMarks.Full.inside i)
  rw [show (10:ℝ)^8 = 100000000 by norm_num] at h
  exact h

private theorem ordered (i j : Rep) :
    B i * B j * Real.exp (px i * px j + py i * py j) ≤ paired z g₀ (rep i) (rep j) := by
  have h := menu_checked (legal := Chart.legal_of Rule.Real.whole)
    root_ok TreeChart.paid_rows_closed SourceLink.ps_length.le i j
  rw [Chart.score_eq,grid_rate,grid_den] at h
  have scale_eq : (Checker.scale : ℝ) = 10^16 := by norm_num [Checker.scale]
  simp only [Chart.menu,scale_eq] at h
  exact h

private theorem interior {ks : List ℕ} {p : Code} (h : Copy.inner p ks = true) :
    ∀ t : Fin ks.length, 0 < ks.get t ∧
      ks.get t < (Copy.erases p (ks.take t.val)).length := by
  induction ks generalizing p with
  | nil => intro t; exact Fin.elim0 t
  | cons k ks ih =>
    rw [Copy.inner,Bool.and_eq_true,decide_eq_true_eq] at h
    rintro ⟨i,hi⟩
    cases i with
    | zero => exact h.1
    | succ i =>
      have hh : i < ks.length := Nat.lt_of_succ_lt_succ hi
      exact ih h.2 ⟨i,hh⟩

private theorem rounded (v t : ℕ) :
    ((((v*t/10^16 : ℕ) : ℤ) : ℝ) / 10^16) ≤
      (v:ℝ) / 10^16 * (((t:ℚ) / 10^16 : ℚ) : ℝ) := by
  rw [Int.cast_natCast]
  have h : ((v*t/10^16 : ℕ) : ℝ) ≤ ((v*t : ℕ) : ℝ) / ((10^16 : ℕ) : ℝ) :=
    Nat.cast_div_le
  refine (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 10^16)).trans_eq ?_
  push_cast
  ring

private theorem row_name {l : List (Code × Mark)} {S lo hi : ℕ}
    (s : Copy.Sheet S lo hi (sourceCodes l)) (z₀ : Fin (sourceCodes l).length)
    (legal : ∀ i, Whole (l.get i).1) (j : Fin s.rows.length) :
    (l.get (home (sourceOf s z₀ (some j)))).1 = (s.rows.get j).reads (sourceCodes l) :=
  sources_named (legal := legal) (sourceOf s z₀ (some j))

private theorem row_budget {l : List (Code × Mark)} {lo hi : ℕ}
    (s : Copy.Sheet (10^16) lo hi (sourceCodes l)) (z₀ : Fin (sourceCodes l).length)
    (j : Fin s.rows.length) :
    (budgetOf s z₀ (some j) : ℝ) / 10^16 ≤
      ((l.get (home (sourceOf s z₀ (some j)))).2.budget : ℝ) / 10^16 *
      (((s.rows.get j).tick / 10^16 : ℚ) : ℝ) :=
  rounded (markAt s z₀ (some j)).budget (s.rows.get j).tick

private theorem mass_bound (j : PaidRow) :
    mass j ≤ B (origin (some j)) * (factorQ j : ℝ) := by
  unfold mass B factorQ origin row
  have h := row_budget (l := ps) (lo := 11125177934813463) (hi := 11267831542479283) sheet seed j
  dsimp only [PaidRow] at *
  with_reducible exact h

private theorem deletion_ok (j : PaidRow) : deletion j := by
  have good : (row j).Good (10^16) 11125177934813463 11267831542479283
      (sourceCodes ps) := sheet.row_good j
  have name : rep (origin (some j)) = (row j).reads (sourceCodes ps) :=
    row_name (l := ps) sheet seed (Chart.legal_of Rule.Real.whole) j
  obtain ⟨G,hG,eq⟩ := Rule.Real.listed_menu Rule.Real.listed (row j)
    (List.getElem_mem (l := sheet.rows) j.isLt)
  refine ⟨⟨G,⟨hG,?_⟩,(code_digits G).trans eq⟩,?_,interior good.interior,?_,?_,?_,?_⟩
  · rintro rfl
    exact good.1.1 (eq.symm.trans rfl)
  · rw [name]
    exact good.2.2.2.1.1
  · rw [name]
    exact ⟨good.2.2.2.1.2.1,good.2.2.2.1.2.2⟩
  · have h := Copy.factor_le root_ok Ticks.Real.floors (row j).label (row j).path
    rw [Copy.factor,good.2.2.2.2] at h
    unfold factorQ
    push_cast
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using h
  · have hp : 0 < budgetOf sheet seed (some j) := by
      rw [Ticks.Full.budget]
      exact Int.natCast_pos.mpr (Ticks.core_pos (Ticks.cellOk_core
        (Ticks.sheet_ok Ticks.Real.law Ticks.Full.table_law j)))
    exact div_pos (Int.cast_pos.mpr hp) (by norm_num)
  exact mass_bound j

theorem storedPrices : L2 :=
  ⟨Ticks.Full.seed_facts.1,fun i => ⟨(source_forest i).1,(source_forest i).2,project_inside i⟩,
    ordered,deletion_ok⟩

end
end PaperLower
