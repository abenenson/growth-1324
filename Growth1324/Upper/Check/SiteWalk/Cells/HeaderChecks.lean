import Growth1324.Upper.Check.Contours.Close.ProductionBanks
import Growth1324.Upper.Check.SiteWalk.Cells.SharedProducts
import Growth1324.Upper.Check.SiteWalk.Cells.FixedHeader
import Growth1324.Upper.Check.SiteWalk.Cells.TierRows

/-! The kernel checks of both headers. Site 16787 closes the fixed state, 448725072 is the weight of
that state. Scale and dual are runs of entries of the coefficient file. -/
namespace PacketFields
open Word22 Folded.Order.Arithmetic
open _root_.Tables (phi fineClose fineUp coarseClose coarseUp)

theorem coarse_words : wordsOK 92 11 coarseOffsets coarseMask coarseZero coarseRoot = true := by
  decide +kernel
theorem fine_words : wordsOK 174 12 fineOffsets fineMask fineZero fineRoot = true := by
  decide +kernel

theorem coarse_pairs : each (pairOK (mapRow8 41016 80) (mapRow8 41096 80)) 80 = true := by
  decide +kernel
theorem fine_pairs : each (pairOK (mapRow8 37496 160) (mapRow8 37656 160)) 160 = true := by
  decide +kernel

theorem coarse_start : each (laneOK phi coarseClose 10 92 16787 448725072 coarseRoot) 92 = true := by
  decide +kernel
theorem fine_start0 : each (laneOK phi fineClose 20 174 16787 448725072 fineRoot) 87 = true := by
  decide +kernel
theorem fine_start1 :
    each (fun l => laneOK phi fineClose 20 174 16787 448725072 fineRoot (87+l)) 87 = true := by
  decide +kernel

theorem fine_start (l : ℕ) (h : l < 174) :
    laneOK phi fineClose 20 174 16787 448725072 fineRoot l = true := by
  rcases Nat.lt_or_ge l 87 with a | a
  · exact each_iff.mp fine_start0 l a
  have e := each_iff.mp fine_start1 (l-87) (by omega)
  rwa [Nat.add_sub_cancel' a] at e

theorem coarse_top : topOK phi coarseUp 92 16787 448725072 coarseRoot = true := by decide +kernel
theorem fine_top : topOK phi fineUp 174 16787 448725072 fineRoot = true := by decide +kernel

theorem coarse_room : squareRoom 192 92 90 = true := by decide +kernel
theorem fine_room : squareRoom 192 174 90 = true := by decide +kernel

/-! ### Refusals -/

/-- The lowest bit of a root word flipped is refused, in both tiers. -/
theorem root_refused :
    laneOK phi coarseClose 10 92 16787 448725072 (coarseRoot ^^^ 1) 0 = false ∧
      laneOK phi fineClose 20 174 16787 448725072 (fineRoot ^^^ 1) 0 = false := by
  constructor <;> decide +kernel

/-- Another root weight, by one, is refused, in both tiers. -/
theorem weight_refused :
    each (laneOK phi coarseClose 10 92 16787 448725073 coarseRoot) 92 = false ∧
      each (laneOK phi fineClose 20 174 16787 448725073 fineRoot) 8 = false := by
  constructor <;> decide +kernel

/-- One bit of the offsets, the mask and the blank word is refused. -/
theorem words_refused : wordsOK 174 12 (fineOffsets ^^^ 1) fineMask fineZero fineRoot = false ∧
    wordsOK 174 12 fineOffsets (fineMask ^^^ 1) fineZero fineRoot = false ∧
      wordsOK 174 12 fineOffsets fineMask (fineZero ^^^ 1) fineRoot = false := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

/-- An absent dual row reads as `-2^63` and is refused. -/
theorem pair_refused : pairOK (mapRow8 37496 160) 0 0 = false := by decide +kernel

end PacketFields
