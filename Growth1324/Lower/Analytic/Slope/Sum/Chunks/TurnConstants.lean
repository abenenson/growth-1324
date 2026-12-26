module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.LabelsOnce
public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.FiveDepths
public import Growth1324.Lower.Analytic.Slope.Packed.Strict.LiteralBlock

/-! # The constants of the evaluator belong to the actual turn

`open_env` proves `OpenEnv` at length 19, with all parts at the same sites. It has no
premise. The sites, the red root and the ready anchors come from `env_cells`, the promoted block from `flat_block`, and
the laws of packed series from `packLaws`.

The theorems after it are those of `Growth1324.Lower.Analytic.Slope.Sum.Half.FromTables` and `Growth1324.Lower.Analytic.Slope.Sum.Pages.LabelsOnce`
without the premise about the constants. The page still needs binding and membership, and the slope needs a cover and leaf rate equality, alongside the tests. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Stored
open Det Forest
open Checker.Direct.Cuts (nodes)
noncomputable section

/-- THE CONSTANTS. One choice of the sites satisfies every part. -/
theorem open_env : OpenEnv := by
  obtain ⟨S,n,nf,_,cell,_,zero,_,H,N⟩ := env_cells packLaws ready18
  exact ⟨S,n,nf,zero,H,N,Strict.flat_block packLaws H.mf cell zero⟩

/-- An accepted label has seven true anchors, five true stopped rows and five true promoted rows. -/
theorem label_facts {u : Forest} {r : Rec} (ok : fullOk u r = true) : RecFacts u r := label_sound open_env ok

end
end Domino.Motif.Eight.Arith.Pack.Stored

namespace Domino.Motif.Eight.Trajectory.SlopePage
open Forest Arith.Pack.Stored
noncomputable section

variable {m : Menu} {f : Frozen m}

/-- One page of chunks, without a premise about the constants. -/
theorem page_sums {t : Ticks} (hf : Binds f t) {n : ℕ} {E : ℕ → List Entry} {c : ℕ → Wide}
    (listed : labelsOf (joined n E) ⊆ m.labels.erase .nil) (all : keysOk (joined n E) = true)
    (keys : ∀ k < n, keysOk (E k) = true) (labels : ∀ k < n, ∀ e ∈ E k, fullOk e.u e.r = true)
    (rates : ∀ k < n, ratesOk t (E k) = true) (sums : ∀ k < n, chunkOk (E k) (c k) = true) :
    WideFacts f (Finset.range 5 ×ˢ labelsOf (joined n E)) (wideSum (Finset.range n) c) :=
  page_facts open_env hf listed all keys labels rates sums

end
end Domino.Motif.Eight.Trajectory.SlopePage

namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Trajectory.SlopePage Eight.Spatial
open Eight.Arith.Pack.Stored (open_env fullOk)
noncomputable section

variable {m : Menu} {P : LawPacket m} {ι : Type} {I : Finset ι} {E : ι → List Entry} {c : ι → Wide}

/-- THE SLOPE HALF FROM TABLES, without a premise about the constants. -/
theorem rising_of_records (cover : Pages (m.labels.erase .nil) I fun k ↦ labelsOf (E k))
    (labels : ∀ k ∈ I, ∀ e ∈ E k, fullOk e.u e.r = true) (keys : ∀ k ∈ I, keysOk (E k) = true)
    (rates : ∀ k ∈ I, ratesOk P.rates.rate (E k) = true) (sums : ∀ k ∈ I, chunkOk (E k) (c k) = true)
    (leaf : P.rates.rate false Eight.leaf 0 = leafRate)
    (accepted : passes (tested (totalBox (wideSum I c).mass) (closeWide (wideSum I c)) lineCells headCell) = true) :
    Join.Rising P.law :=
  rising_of_tables open_env cover labels keys rates sums leaf accepted

end
end Domino.Motif.Bind
