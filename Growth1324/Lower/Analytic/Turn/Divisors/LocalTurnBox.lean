module

public import Growth1324.Lower.Analytic.Turn.Divisors.SeparatedDivisors
public import Growth1324.Lower.Analytic.Turn.Station.Pivots
public import Growth1324.Lower.Analytic.Turn.Time.PathChecks

/-! # Closed stationary checks and the local turn box -/
@[expose] public section
namespace Domino.Motif.Eight.BlockDiv
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Set

theorem allChecks : PathChecks8 ∧ BlockChecks8 ∧ ExitChecks8 := by
  exact ⟨WideTime.path,blocks,ChordSigns.exitChecks⟩

/-- Positivity uses the wide box, while the three pivot guards hold on rect. -/
theorem turnBox {x : Point} (h : x ∈ wide) :
    crossingSize x.2.1 ∧ safeAt x.1 x.2.1 x.2.2 ∧
    ∀ k ∈ ({none,some 0} : Set (Option ℕ)),
      (frozenBlock k x).Pivots ∧ (frozenBlock k x).divisor x.1 ≠ 0 := by
  have r := wide_rect h
  refine ⟨window_size ⟨h.1.2.1,h.2.2.1⟩,safe_rect.safe r,?_⟩
  intro k hk
  refine ⟨pivotsRect8 r k,?_⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl
  · exact (blocks.full x h).ne'
  exact (blocks.cut x h).ne'

theorem offSiteWide {x : Point} (h : x ∈ wide) :
    x.2.1 ≤ 1/5 ∧ OffSite x.1 x.2.1 x.2.2 := by
  obtain ⟨sz,_,b⟩ := turnBox h
  exact sz.off (geometry.1.trans h.1.1) b

/-- Supply the endpoint inequalities and box test for `Section8.turn` at `left` and `right`. The trajectory, speed signs
and containment of its open crossing segment are separate inputs. -/
theorem turnOfSection {f : ℝ → Point} (sec : Section8 f 0 right) (start : f 0 = startPoint)
    (rise : ∀ s ∈ Ioc 0 left, ∀ u d, speed8 (f s) u d → 0 < u)
    (fall : ∀ u d, speed8 (f right) u d → u < 0)
    (inside : ∀ s ∈ Ioo left right, f s ∈ wide) :
    ∃ w ∈ Ioo left right, ∃ D, Turn (size8 f) (value8 f) w D ∧
      OffSite w (size8 f w) (value8 f w) ∧ speed8 (f w) 0 D ∧ crossingSize (size8 f w) := by
  obtain ⟨a,b,c,d,e,_⟩ := geometry
  refine sec.turn start a (b.trans c).le (d.le.trans (e.trans (by norm_num))) rise fall ?_
  intro s hs
  have hs' : s ∈ Icc (0:ℝ) right := ⟨le_trans (by norm_num) (a.trans hs.1.le),hs.2.le⟩
  have eq : (f s).1 = s := congrArg Prod.fst (sec.coords hs')
  have hx := turnBox (inside s hs)
  rw [eq] at hx
  exact hx

end Domino.Motif.Eight.BlockDiv
