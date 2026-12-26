module

public import Growth1324.Lower.Analytic.Slope.Sum.Half.FromTables

/-! # The chunks of one page cover its labels once

Distinct keys over all chunks of a page give disjoint chunks. The number of comparisons
is quadratic in the page, so this is a test for one page and not for the menu. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory.SlopePage
open Forest Station Spatial Arith
open Arith.Pack.Stored (OpenEnv fullOk label_sound)
noncomputable section

/-- The entries of the first `n` chunks. -/
def joined (n : ℕ) (E : ℕ → List Entry) : List Entry := (List.range n).flatMap E

theorem pages_of_keys {n : ℕ} {E : ℕ → List Entry} (h : keysOk (joined n E) = true) :
    Pages (labelsOf (joined n E)) (Finset.range n) fun k ↦ labelsOf (E k) where
  cover := by
    ext u
    simp only [labelsOf,joined,List.mem_toFinset,List.mem_map,List.mem_flatMap,List.mem_range,Finset.mem_biUnion,
      Finset.mem_range]
    exact ⟨fun ⟨e,⟨k,hk,he⟩,q⟩ ↦ ⟨k,hk,e,he,q⟩,fun ⟨k,hk,e,he,q⟩ ↦ ⟨e,⟨k,hk,he⟩,q⟩⟩
  apart := by
    have d := keys_nodup h
    rw [joined,List.map_flatMap] at d
    have p : (List.range n).Pairwise fun i j ↦ List.Disjoint ((E i).map Entry.u) ((E j).map Entry.u) :=
      (List.nodup_flatMap.mp d).2
    have s : Std.Symm fun i j ↦ List.Disjoint ((E i).map Entry.u) ((E j).map Entry.u) := ⟨fun _ _ s ↦ s.symm⟩
    intro i hi j hj ne
    have q := p.forall (List.mem_range.mpr (Finset.mem_range.mp (Finset.mem_coe.mp hi)))
      (List.mem_range.mpr (Finset.mem_range.mp (Finset.mem_coe.mp hj))) ne
    exact List.disjoint_toFinset_iff_disjoint.mpr q

variable {m : Menu} {f : Frozen m}

/-- THE RECORD OF ONE PAGE from its chunks. -/
theorem page_facts (constants : OpenEnv) {t : Ticks} (hf : Binds f t) {n : ℕ} {E : ℕ → List Entry} {c : ℕ → Wide}
    (listed : labelsOf (joined n E) ⊆ m.labels.erase .nil) (all : keysOk (joined n E) = true)
    (keys : ∀ k < n, keysOk (E k) = true) (labels : ∀ k < n, ∀ e ∈ E k, fullOk e.u e.r = true)
    (rates : ∀ k < n, ratesOk t (E k) = true) (sums : ∀ k < n, chunkOk (E k) (c k) = true) :
    WideFacts f (Finset.range 5 ×ˢ labelsOf (joined n E)) (wideSum (Finset.range n) c) := by
  have pages := pages_of_keys all
  have v : Pages (Finset.range 5 ×ˢ labelsOf (joined n E)) (Finset.range n)
      fun k ↦ Finset.range 5 ×ˢ labelsOf (E k) := by
    refine ⟨?_,fun i hi j hj n ↦ Finset.disjoint_product.mpr (.inr (pages.apart hi hj n))⟩
    ext ⟨d,u⟩
    rw [Finset.mem_product,pages.cover]
    simp only [Finset.mem_product,Finset.mem_biUnion]
    exact ⟨fun ⟨hd,k,hk,hu⟩ ↦ ⟨k,hk,hd,hu⟩,fun ⟨k,hk,hd,hu⟩ ↦ ⟨hd,k,hk,hu⟩⟩
  refine WideFacts.total v fun k hk ↦ ?_
  have hk := Finset.mem_range.mp hk
  refine chunk_facts hf (fun e he ↦ listed ?_) (keys k hk) (rates k hk)
    (fun e he ↦ label_sound constants (labels k hk e he)) (sums k hk)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,he⟩,rfl⟩)

end
end Domino.Motif.Eight.Trajectory.SlopePage
