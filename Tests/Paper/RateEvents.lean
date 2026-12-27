import Tests.Paper.RootCounts

/-! # Section 5.4, the equation (45), (eq:events), each rate with its own counting function -/
namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind Domino.Checker.Direct.Cuts
open Finset
noncomputable section

/-- κ*(T), the sum of the numbers κ(w) over the roots w of T*, Section 5.4. -/
def κstar (T : Forest) : ℝ := rootSum .nil T.mirror

/-- The labels Ĝ ≠ G whose promotion is G ≠ ∅ are the nonempty labels that the library uses. -/
private theorem before_label {G : Forest} (ne : G ≠ .nil) (i : ℕ) (T : Forest) :
    (law.rates i).children G (fun v ↦ Eight.vEvent true v i T) =
      ∑ G' ∈ labels with G' ≠ G ∧ promote G' = G, Nge G' i T := by
  change ∑ v ∈ labels.erase .nil, (if promote v = G then Eight.vEvent true v i T else 0) = _
  rw [← sum_filter]
  symm
  refine sum_congr ?_ fun v hv ↦ Nge_eq (mem_erase.mp (mem_filter.mp hv).1).1 i T
  ext v
  simp only [mem_filter,mem_erase]
  constructor
  · rintro ⟨m,-,p⟩
    refine ⟨⟨?_,m⟩,p⟩
    rintro rfl
    exact ne p.symm
  · rintro ⟨⟨h,m⟩,p⟩
    refine ⟨m,?_,p⟩
    rintro rfl
    exact (promote_lt h).ne (congrArg nodes p)

/-- Equation (45), (eq:events). The outer sum runs over 0 ≤ i ≤ 4, G over the nonempty labels and G'
over the labels Ĝ ≠ G whose promotion is G. -/
theorem eq_events (T : Forest) :
    κstar T = ∑ i ∈ range 5, ∑ G ∈ labels.erase .nil,
      (Real.log (rEq G i / β) * Neq G i T +
        Real.log (rGt G i / β) * (Nge G i T - Neq G i T -
          ∑ G' ∈ labels with G' ≠ G ∧ promote G' = G, Nge G' i T)) := by
  rw [κstar,rootSum_mirror,Eight.root_sources]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Eight.atDepth,Rates.signed_eq,Rates.disjoint]
  refine sum_congr rfl fun G hG ↦ ?_
  have hG' : G ∈ labels.erase .nil := hG
  obtain ⟨ne,mem⟩ := mem_erase.mp hG'
  have mem' : G ∈ Rule.Real.menu.labels := mem
  have base : (law.rates i).T .nil = β := by
    change law.rate true (Rule.Real.menu.label .nil) i = law.base
    rw [Rule.Real.menu.exact_label Rule.Real.menu.empty,law.virtual]
  have same : (law.rates i).r G = rEq G i := by
    change law.rate false (Rule.Real.menu.label G) i = law.rate false G i
    rw [Rule.Real.menu.exact_label mem']
  have promoted : (law.rates i).T G = rGt G i := by
    change law.rate true (Rule.Real.menu.label G) i = law.rate true G i
    rw [Rule.Real.menu.exact_label mem']
  simp only [Rates.gain,Rates.residual,base,same,promoted]
  rw [before_label ne,Neq_eq,Nge_eq ne]
  ring

/-- info: 'PaperLower.eq_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_events

end
end PaperLower
