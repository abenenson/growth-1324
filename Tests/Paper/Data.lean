import Tests.Paper.DataPlans
import Growth1324.Lower.Check.RunSupply
import Growth1324.Lower.Finite.Sites.Walks.AllSites

/-! # Section 4.1, the stored data satisfy the conditions (L1), (L2) and (L3)

The rational witnesses come from the stored site columns. -/

namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind
open Domino.Checker Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Domino.Motif.Bind.Ticks.Real (ps seed)
open Domino.Motif.Bind.Ticks.Full (sheet)
noncomputable section

open Assembly
open Rule.Real (place menu tree)
open Rule.Lanes.Data (columns tests_of_supply)
open Ticks.Full (picks found table_law)

private abbrev siteData (a : Fin 80) := (LowerTop.recordOf a (columns a)).data place
private abbrev runData := LowerTop.runs KeepStore.supply.keep

private def rationalTick (n : ℤ) : ℚ := (n : ℚ) / 10^16

private theorem tick_cast (n : ℤ) : (rationalTick n : ℝ) = tick n := by
  simp [rationalTick,tick]

private def dAt (a : Fin 80) (i : Rep) := rationalTick ((siteData a).discount i)

private theorem first (a : Fin 80) : G1 a (dAt a) := by
  intro i
  have pay := SourceMarks.Full.pay (D := siteData)
    (fun b => (LowerTop.recordOf_reads b (columns b)).sources) a i
  obtain ⟨feasible,le⟩ := pay_sound pay
  have nonneg : 0 ≤ (siteData a).discount i := by
    obtain ⟨y,hy,lane⟩ := SiteWords.Real.fee_present (i.isLt.trans_eq SourceLink.ps_length)
    change 0 ≤ ((BillTest.Store.lanes.site a).discount i.val).getD 0
    rw [LowerTop.site_discount,hy,Option.map_some,Option.getD_some]
    exact (lane a).1.stored.le
  constructor
  · exact div_nonneg (by exact_mod_cast nonneg) (by norm_num)
  rw [dAt,tick_cast]
  rw [show (10:ℝ)^8 = 100000000 by norm_num] at le
  exact le.trans (Transport.Gibbs.Network.trial_le _ feasible)

private theorem pick_eq_of {l : List (Code × Mark)} {S lo hi : ℕ}
    (whole : Chart.wholeOk l = true) (factors : floorTest S lo hi = true)
    (s : Copy.Sheet S lo hi (sourceCodes l)) (z₀ : Fin (sourceCodes l).length)
    (empty : (l.get (home z₀)).1 = []) (pos : 0 < (markOf z₀).budget)
    (listed : ∀ e ∈ s.rows, ∃ f ∈ menu.labels, digits f = e.label)
    (live : ∀ i, s.rows[i].label = [1] → 0 < budgetOf s z₀ (some i)) (p : Code) :
    (LowerTop.pickedOf (m := menu) whole root_ok factors s z₀ empty pos listed live).pick p =
      pickOf (picksOf s) p := picksOf_eq s p

private theorem pick_eq (p : Code) :
    LowerTop.assignment.pick p = pickOf (picksOf sheet) p := by
  unfold LowerTop.assignment
  exact pick_eq_of Rule.Real.whole Ticks.real_factors sheet seed Ticks.Full.seed_facts.1
    Ticks.Full.seed_facts.2.1 (Rule.Real.listed_menu Rule.Real.listed) Ticks.Full.live p

private theorem budgets (j : Option PaidRow) :
    LowerTop.prices.budget j = tick (budgetOf sheet seed j) := rfl

private theorem runFacts : RunFacts LowerTop.assignment Join.grid root8 runData :=
  facts_of KeepStore.supply.grid root_ok KeepStore.supply.box KeepStore.supply.boxes
    pick_eq KeepStore.supply.paths KeepStore.supply.low

private theorem bills (a : Fin 80) :
    BillLaw (picksOf sheet) none (budgetOf sheet seed)
      (fun j => (siteData a).discount (origin j)) runData (siteData a).chain (siteData a).bills :=
  BillTest.Store.bills_of (D := siteData) table_law Rule.Real.same_cell
    (fun b => (LowerTop.recordOf_reads b (columns b)).bills)
    (fun b => (LowerTop.recordOf_reads b (columns b)).first)
    (fun b => (LowerTop.recordOf_reads b (columns b)).second)
    (BillTest.Store.store_agrees (BillTest.Store.copy_law table_law Rule.Real.same_cell)
      KeepStore.supply.keep) KeepStore.supply.root KeepStore.supply.picked a

private def hat (S : FloorTable) (C : ChainTable) : GapState → ℚ
  | none => rationalTick (C.z 4)
  | some (i,F,b) => rationalTick (S.slack b F i)

private theorem site_bounds {S : FloorTable} {C : ChainTable}
    (fs : FloorLaw menu S) (hc : ChainLaw menu LowerTop.packet.rates S C) :
    SiteBounds _ (chainOf LowerTop.packet.rate_ok fs hc) (hat S C) where
  base := rfl
  rates _ _ _ := rfl
  star := tick_cast (C.z 4)
  atState i f b := tick_cast (S.slack b f i)

private theorem site (a : Fin 80) :
    ∃ h, G2 h ∧ G3 (dAt a) ∧ G4 (dAt a) h ∧ G5 (dAt a) h ∧ G6 (dAt a) h := by
  let D := siteData a
  let S := D.floors LowerTop.packet.rates
  let ch := D.charges Rule.widths picks runData
  have tests := tests_of_supply KeepStore.supply rfl a
  obtain ⟨safe,rows,falls⟩ := Rule.Real.site_floors (LowerTop.recordOf a (columns a))
    tests.start tests.floors
  have fs : FloorLaw menu S := Rule.floorsBy_floor rows falls
  have hc : ChainLaw menu LowerTop.packet.rates S D.chain :=
    Rule.floorsBy_chain LowerTop.packet.rate_ok tests.start safe
  have low : ∀ f ∈ menu.labels, 0 ≤ S.lower f 0 :=
    Rule.floorsBy_low (Int.natCast_nonneg _) rows safe
  let c := chainOf LowerTop.packet.rate_ok fs hc
  have bounds := site_bounds fs hc
  have eq : weights (dAt a) = fun j => tick (D.discount (origin j)) :=
    funext fun _ => tick_cast _
  have L : Ledger LowerTop.assignment (weights (dAt a)) Join.grid root8 c := by
    rw [eq]
    exact ledgerOf root_ok pick_eq budgets runFacts hc (bills a)
  refine ⟨hat S D.chain,bounds.second,third L,bounds.fourth L,bounds.fifth L,bounds.sixth L ?_⟩
  rw [eq]
  intro mode p hp ne
  have fin : Rule.payOk LowerTop.packet.rates S ch mode p
      (Rule.state LowerTop.packet.rates S D.chain ch mode p) = true :=
    Rule.Grove.walk_sound Rule.Real.tree_grows (tests.walks mode) p (Rule.Real.tree_cover p hp ne)
  have ok := Rule.plan_of_laws (L := picksOf sheet) (T := runData) (D := D.bills)
    (ch := ch) LowerTop.packet.rate_ok hc low KeepStore.supply.nn
    (fun x hx => ((bills a).2.2.2 x hx).2.2)
    (fun f _ => Rule.charges_law (paid_eq sheet found) f) hp ne fin
  exact ⟨planOf hc hp ok fun _ hq _ pos le => amounts_low root_ok pick_eq budgets
    Rule.Real.menu_codes runFacts hc (bills a) hq pos le⟩

theorem storedSites : L3 := by
  intro a
  obtain ⟨h,tests⟩ := site a
  exact ⟨dAt a,h,first a,tests⟩

/-- The stored data satisfy the three conditions of the lower argument. -/
theorem storedData : PaperLower.L1 ∧ PaperLower.L2 ∧ PaperLower.L3 :=
  ⟨storedLaw,storedPrices,storedSites⟩

/-- info: 'PaperLower.storedData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms storedData

end
end PaperLower
